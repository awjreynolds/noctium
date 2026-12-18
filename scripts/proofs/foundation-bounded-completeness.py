"""Associate decoded BoundedScalars evidence with the open Foundation role."""
import argparse
import hashlib
import json
from pathlib import Path
import runpy
import shutil
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
OPERATION = "BoundedScalars.apply"
ROLE = "native-completeness"
MODEL = "9a4b5ee9509dfc5a195216ba66c13dea69ddbbe7eacbeeb519d9319db5319b44"
EXPORT = "26bf45fef6cedf1164f84e8d13a3a5bd230584d1cc63d86c2ae0c14a9fbf17ff"
STATEMENT = "Noctium.BoundedScalarsPolicyModel.completeness"
PROOF = "Noctium.BoundedScalarsPolicyBridge.completeness"
PROPOSITION = "b893bcf2a1a40b66dedbb328ee3f0808a1ceaf59e2a260753fe5ab61202367d3"
CERTIFICATE_FILE = "tests/scalars/BoundedScalarsIdentity.lean"
CERTIFICATE = "Noctium.Verification.BoundedScalarsIdentity.check_sound"
POLICY = "Noctium.BoundedScalarsVerification.policy"
AXIOMS = ["propext", "Classical.choice", "Quot.sound"]


def encode(record):
    return (json.dumps(record, sort_keys=True, separators=(",", ":")) + "\n").encode()


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def provenance(profile_digest, target, source_model, source_export, source_files, artifacts):
    return {
        "operation": OPERATION, "foundationProfileSha256": profile_digest,
        "target": {name: target[name] for name in ("name", "sha256")},
        "sourcePolicy": POLICY, "sourceModelSha256": source_model,
        "sourceProofExportSha256": source_export, "sourceFilesSha256": source_files,
        "artifactSha256": artifacts,
    }


def completeness_record(identity, proposition):
    if not isinstance(proposition, str) or sha(proposition.encode()) != PROPOSITION:
        raise ValueError("BoundedScalars completeness proposition differs from the reviewed theorem")
    return {
        "schemaVersion": 1, "kind": "lean-decoded-operation-support", "role": ROLE,
        "identity": identity, "statementDeclaration": STATEMENT, "proofDeclaration": PROOF,
        "proposition": proposition, "kernelAxioms": AXIOMS, "modelSha256": MODEL,
        "proofExportSha256": EXPORT, "certificateDeclaration": CERTIFICATE,
        "assumptions": ["The source invocation is admitted by the registered policy.",
                        "The checked certificate identifies the exact production plan and call bytes.",
                        "The state model receives the actual prior cell."],
        "executionScope": "Decoded ZKIR and Impact models for BoundedScalars.apply",
        "unmetCriterion": "Agreement with supported native execution in the production implementation.",
        "external": ["host ABI", "Rust processor agreement", "proving and verification", "deployment", "finality"],
    }


def replay(identity, artifacts):
    """Check the original Lean bridge plus the certificate on a private byte snapshot."""
    bridge = runpy.run_path(str(HERE / "check-bounded-scalars-policy.py"))
    tools = bridge["OP"]
    tmp = ROOT / "build/experiments"
    tmp.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(prefix="bounded-completeness-", dir=tmp) as directory:
        scratch = Path(directory)
        snapshot = scratch / "artifacts"
        snapshot.mkdir()
        for name, digest in identity["artifactSha256"].items():
            path = snapshot / name
            shutil.copyfile(artifacts / name, path)
            if sha(path.read_bytes()) != digest:
                raise ValueError(f"BoundedScalars certificate input differs from checked identity: {name}")
        report = bridge["run"](argparse.Namespace(export_model=None, trusted_model_sha256=MODEL), scratch)
        (row,) = [row for row in report["roles"] if row["statement"] == STATEMENT]
        if (report["operation"] != OPERATION or report["modelSha256"] != MODEL
                or report["proofExportSha256"] != EXPORT or row["proof"] != PROOF
                or row["axioms"] != AXIOMS):
            raise ValueError("BoundedScalars completeness replay provenance mismatch")
        env = tools["producer_env"](scratch / "imports")
        certificate = subprocess.run(
            ["lean", "-DElab.async=false", "-DwarningAsError=true", "--run", CERTIFICATE_FILE, str(snapshot)],
            cwd=ROOT, env=env, stdout=subprocess.PIPE, text=True, check=True, timeout=120)
        axioms = ", ".join(AXIOMS)
        if f"'{CERTIFICATE}' depends on axioms: [{axioms}]" not in certificate.stdout.splitlines():
            raise ValueError("BoundedScalars exact byte certificate axiom closure changed")
    return completeness_record(identity, row["proposition"])


def retained(raw, identity):
    """Match a digest-verified record to this operation review."""
    record = json.loads(raw)
    expected = completeness_record(identity, record["proposition"])
    if record != expected or raw != encode(expected):
        raise ValueError("BoundedScalars completeness record provenance differs from this review")
    return record


def attach(rows, record):
    (row,) = [row for row in rows if row["role"] == ROLE and row["operation"] == OPERATION]
    if row["status"] != "open" or row["dischargeEvidence"] is not None:
        raise ValueError("BoundedScalars supplementary evidence belongs to the open completeness role")
    row["supplementaryEvidence"] = [record]
