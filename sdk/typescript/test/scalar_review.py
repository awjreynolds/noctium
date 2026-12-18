"""Bind a development-only review to the exact ScalarWitness proposition set."""
import hashlib
import json
from pathlib import Path
import runpy

ROOT = Path(__file__).resolve().parents[3]
REVIEW = ROOT / "docs/development/sdk-scalar-policy-review.json"
RENDER = runpy.run_path(str(ROOT / "scripts/proofs/proof-profile-v1.py"))["render_json"]
PIN = "1c758fe78b031ce15e70583be40969f738149bff7b5b5b4916aed6632111378b"


def verify_review(raw, report, report_pin, operation_pin, projections):
    if hashlib.sha256(raw).hexdigest() != PIN:
        raise ValueError("unreviewed ScalarWitness policy record")
    review = json.loads(raw)
    roles = report["roles"]
    models = {r["role"]: r["provenance"]["modelSha256"] for r in roles}
    if (review["releaseApproved"] is not False or review["operation"] != report["operation"]
            or review["proofProfileSha256"] != report_pin
            or hashlib.sha256(RENDER(report).encode()).hexdigest() != report_pin
            or review["operationProfileSha256"] != operation_pin
            or review["reviewedProjections"] != projections
            or len(models) != len(roles) or review["modelSha256"] != models
            or any(r["policyDeclaration"] != review["policy"] for r in roles
                   if r["role"] in ("functional", "privacy"))):
        raise ValueError("ScalarWitness development review does not cover this subject")
    return PIN
