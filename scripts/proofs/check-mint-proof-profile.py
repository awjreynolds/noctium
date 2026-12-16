"""Bind fresh mint theorem exports to a separately supplied statement pin."""
import hashlib
import json
from pathlib import Path
import runpy
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
CASE = runpy.run_path(str(HERE / "check-confidential-token-mint-case.py"))
ART = runpy.run_path(str(HERE / "check-confidential-token-mint.py"))
PROFILE = runpy.run_path(str(HERE / "proof-profile-v1.py"))
# The fourth statement belongs to this profile. The historical case policy
# continues to name the original three declarations.
ROLES = {
    "source": (CASE["SOURCE_POLICY"]["sourceTheorem"],
               "b47a87d63f91848f156a83d43df9a6906699754e9fa252628aaf698d98110304"),
    "credit": (CASE["SOURCE_POLICY"]["creditTheorem"],
               "d544ea87f99e3013760884602ce9916197ee31d2ab1997c1740c0f12c9463f60"),
    "processor": (CASE["SOURCE_POLICY"]["processorTheorem"],
                  "9848ff29f103f58168dfc99ca769b4c13916fdfe3d0cbe1f3f161279f27466e4"),
    "packed": ("OpenZeppelinPort.ConfidentialTokenMintProcessorStatement.packed_mint",
               "ed6e46eb90ec688fc02cea234789d65ebcbc73fa200385d7df96867f5eaa0dbf"),
}
AXIOMS = ["propext", "Classical.choice", "Quot.sound"]


def digest(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def roles(results):
    if not isinstance(results, list) or len(results) != len(ROLES):
        raise ValueError("mint role count mismatch")
    records = []
    for (role, (proof, expected)), item in zip(ROLES.items(), results):
        anchor = "MintAudit." + role
        if (item["anchor"] != anchor or item["proof"] != proof or item["axioms"] != AXIOMS
                or item["proposition"] != item["modelProposition"]
                or hashlib.sha256(item["proposition"].encode()).hexdigest() != expected):
            raise ValueError("mint role mismatch: " + role)
        records.append({
            "schemaVersion": 1, "role": role, "obligationDeclaration": anchor,
            "policyDeclaration": anchor, "proofDeclaration": proof,
            "proposition": item["proposition"], "policyNormalizedProposition": item["modelProposition"],
            "axioms": item["axioms"],
        })
    return records


def audit(scratch, pin):
    model, proof = scratch / "model.ndjson", scratch / "proof.ndjson"
    if digest(model) != pin:
        raise ValueError("mint model pin mismatch")
    proof_pin = digest(proof)
    files = ART["check"](ROOT, scratch / "artifacts")
    if (ART["PINS"] != CASE["MINT_CHECKER_PINS"] or
            ART["substitution_controls"](files) != CASE["ARTIFACT_EXPECTED_REJECTIONS"]):
        raise ValueError("mint artifact controls mismatch")
    result = subprocess.run(["lean", "--run", "scripts/proofs/AuditMintExport.lean", model, proof],
                            cwd=ROOT, stdout=subprocess.PIPE, check=True, timeout=900)
    if digest(model) != pin or digest(proof) != proof_pin:
        raise ValueError("mint exports changed during replay")
    records = roles(json.loads(result.stdout))
    provenance = {
        "sourceSha256": {ART["SOURCE"]: ART["PINS"][ART["SOURCE"]]},
        "artifactSha256": CASE["ARTIFACT_SHA256"], "relatedEvidenceSha256": {},
        "modelSha256": pin, "proofExportSha256": proof_pin,
    }
    target = ART["PROFILE"]
    assumptions = PROFILE["kernel_axiom_assumptions"](records)
    assumptions.append({"kind": "model", "identity": pin, "status": "assumed",
                        "description": "Trust the supplied statement model and the premises in each proposition.",
                        "usedBy": [r["proofDeclaration"] for r in records]})
    return PROFILE["build"](
        operation=CASE["OPERATION"], profile={"name": json.loads(files[target])["name"],
                                              "sha256": ART["PINS"][target]},
        role_records=records, expected_roles=[{"role": key} for key in ROLES],
        provenance=provenance, assumptions=assumptions, gates=[
            {"name": "kernel", "status": "checked", "repairAction": None,
             "evidence": "Four proof terms replayed against pinned propositions in a fresh Lean kernel."},
            {"name": "artifact-identity", "status": "checked", "repairAction": None,
             "evidence": "Fresh mint files matched the target and passed substitution checks."},
            {"name": "runtime", "status": "missing", "evidence": "The processor is a Lean model.",
             "repairAction": "Prove correspondence with the deployed Rust processor and authenticated ledger reads."},
            {"name": "independent-review", "status": "missing", "evidence": "Local replay only.",
             "repairAction": "Independently review the model, premises, compiler and release policy."},
        ])


def publish(report, directory):
    directory.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=directory.parent) as temporary:
        staging = Path(temporary) / "report"
        staging.mkdir()
        (staging / "proof-profile.json").write_text(PROFILE["render_json"](report))
        (staging / "proof-profile.md").write_text(PROFILE["render_markdown"](report))
        if directory.exists() or directory.is_symlink():
            raise ValueError("report directory already exists")
        staging.rename(directory)


if __name__ == "__main__":
    work, trusted_pin, output = sys.argv[1:]
    publish(audit(Path(work), trusted_pin), Path(output))
