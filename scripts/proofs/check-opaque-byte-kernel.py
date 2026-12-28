"""Check four OpaqueBytes roles against a reviewed model in a fresh Lean kernel."""
import hashlib
import json
from pathlib import Path
import runpy
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
MODEL = "5368f27bfd057b1cf2d08acd82c476decd6ee80c8989afabcc1cdc275c56b244"
ROLES = (
    "OpaqueByteWitnessDisclosure.authorized",
    "OpaqueByteWitnessDisclosure.two_run",
    "OpaqueByteWitnessNative.checked_roundtrip",
    "OpaqueByteCellRoundtrip.write_read_roundtrip",
)


def digest(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def audit(work):
    artifacts = runpy.run_path(str(HERE / "check-opaque-byte-witness.py"))
    model, proofs = work / "model.ndjson", work / "proofs.ndjson"
    for path in (model, proofs):
        if path.is_symlink() or not path.is_file() or not 0 < path.stat().st_size <= 256 * 1024**2:
            raise ValueError("expected bounded declaration data")
    if digest(model) != MODEL:
        runpy.run_path(str(Path(__file__).with_name("pin_review.py")))["review"]("OpaqueBytes model", MODEL, digest(model), after=model.read_bytes(), sources=("proofs", "Noctium"))
        raise ValueError("unreviewed OpaqueBytes policy model")
    proof_pin = digest(proofs)
    result = subprocess.run(
        ["lean", "--run", "scripts/proofs/AuditOpaqueByteWitness.lean", model, proofs],
        cwd=ROOT, stdout=subprocess.PIPE, check=True, timeout=600)
    if digest(model) != MODEL or digest(proofs) != proof_pin:
        raise ValueError("declaration data changed during replay")
    rows = json.loads(result.stdout)
    for row, proof in zip(rows, ROLES, strict=True):
        if (row["proof"] != proof or row["policy"] != "OpaqueByteWitnessPolicy." + proof.split(".")[-1]
                or not row["proposition"] or not set(row["axioms"]) <= {"propext", "Classical.choice", "Quot.sound"}):
            raise ValueError("unexpected OpaqueBytes proof role")
    artifacts["check"](work / "full", work / "selected")
    return {"schemaVersion": 1, "scope": "opaque-bytes-cell-kernel",
            "modelSha256": MODEL, "proofExportSha256": proof_pin,
            "artifactSha256": artifacts["pins"], "roles": rows,
            "exclusions": ["native compressor implementation", "host authentication", "finality"]}


if __name__ == "__main__":
    if len(sys.argv) != 2:
        sys.exit("expected one replay directory")
    try:
        report = audit(Path(sys.argv[1]).resolve())
    except (OSError, KeyError, ValueError) as error:
        sys.exit(str(error))
    print(json.dumps(report, sort_keys=True, separators=(",", ":")))
