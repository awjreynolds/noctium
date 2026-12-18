#!/usr/bin/env python3
"""Export or check BoundedScalars policy bridge statements with existing Lake dependencies.

Run from a trusted checkout. Review the exported model independently before
supplying its SHA-256. The kernel receives declaration data only.
"""
import argparse
import json
import os
from pathlib import Path
import re
import runpy
import shutil
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
OP = runpy.run_path(str(HERE / "check-bounded-scalars-operation.py"))
TOOLS = OP["TOOLS"]
MODEL = "BoundedScalarsPolicyModel"
BRIDGE = "proofs.BoundedScalarsPolicyBridge"
ROLES = ("soundness", "completeness", "rejected", "progress", "public_transcript")
STATEMENTS = ["Noctium.BoundedScalarsPolicyModel." + role for role in ROLES]
PROOFS = ["Noctium.BoundedScalarsPolicyBridge." + role for role in ROLES]


def digest(path):
    if path.is_symlink() or not path.is_file() or not 0 < path.stat().st_size <= TOOLS["LIMIT"]:
        raise ValueError(f"expected bounded declaration data at {path}")
    return TOOLS["digest"](path)


def check_pin(model, expected):
    if digest(model) != expected:
        raise ValueError("BoundedScalars policy model pin mismatch")


def audit(model, proofs, expected):
    check_pin(model, expected)
    proof_digest = digest(proofs)
    # Drop producer search paths before invoking the trusted audit program.
    env = os.environ.copy()
    env.pop("LEAN_PATH", None)
    env.pop("LEAN_SRC_PATH", None)
    result = subprocess.run(
        ["lake", "env", "lean", "-D", "Elab.async=false", "-D", "warningAsError=true",
         "--run", "scripts/proofs/AuditBoundedScalarsPolicy.lean", model, proofs],
        cwd=ROOT, env=env, stdout=subprocess.PIPE, check=True, timeout=600)
    check_pin(model, expected)
    if digest(proofs) != proof_digest:
        raise ValueError("BoundedScalars proof export changed during replay")
    rows = json.loads(result.stdout)
    for row, anchor, proof in zip(rows, STATEMENTS, PROOFS, strict=True):
        if (row["statement"] != anchor or row["proof"] != proof or not row["proposition"]
                or not set(row["axioms"]) <= set(OP["AXIOMS"])):
            raise ValueError(f"unexpected policy role for {proof}")
    return {"schemaVersion": 1, "scope": "bounded-scalars-policy-bridge", "operation": "BoundedScalars.apply",
            "modelSha256": expected, "proofExportSha256": proof_digest, "roles": rows,
            "premises": ["certifiedBytes plan call", "registered policy admission", "actual prior cell"],
            "observer": "Successful admitted source outcomes and ordered Impact groups.",
            "exclusions": ["host encoding", "upstream processor agreement", "proof verification",
                           "deployment", "finality", "timing", "failure privacy"],
            "releaseApproved": False}


def run(args, scratch):
    env = OP["producer_env"](scratch / "imports")
    for module in ("examples.BoundedScalars", "proofs.BoundedScalarsVerification",
                   "proofs.BoundedScalarsIdentity", OP["MODULE"]):
        OP["compile_module"](module, ROOT, env)
    OP["compile_module"](MODEL, HERE, env)
    model = scratch / "model.ndjson"
    OP["export"](model, MODEL, [*STATEMENTS, *OP["AXIOMS"]], env)
    if args.export_model:
        measured = digest(model)
        with model.open("rb") as src, args.export_model.open("xb") as dst:
            shutil.copyfileobj(src, dst)
        return {"status": "exported-for-review", "modelSha256": measured}

    check_pin(model, args.trusted_model_sha256)
    OP["compile_module"](BRIDGE, ROOT, env)
    proofs = scratch / "proofs.ndjson"
    OP["export"](proofs, BRIDGE, PROOFS, env)
    return audit(model, proofs, args.trusted_model_sha256)


def main():
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--export-model", type=Path, metavar="NEW_FILE")
    mode.add_argument("--trusted-model-sha256", metavar="DIGEST")
    args = parser.parse_args()
    if args.trusted_model_sha256 is not None and not re.fullmatch("[a-f0-9]{64}", args.trusted_model_sha256):
        parser.error("expected lowercase SHA-256")
    root = ROOT / "build/experiments"
    root.mkdir(parents=True, exist_ok=True)
    try:
        with tempfile.TemporaryDirectory(prefix="bounded-policy-", dir=root) as directory:
            report = run(args, Path(directory))
    except (OSError, ValueError, subprocess.SubprocessError) as error:
        parser.error(str(error))
    print(json.dumps(report, sort_keys=True, separators=(",", ":")))


if __name__ == "__main__":
    main()
