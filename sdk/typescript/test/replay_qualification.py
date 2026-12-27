"""Recheck the selected SDK policy and actual compiler outputs at both ledger boundaries."""
import hashlib
import os
from pathlib import Path
import runpy

from replay_corpus import EDITION, ROOT
from replay_evidence import OPERATION_SHA256, operation_profile

COVERAGE = EDITION["COVERAGE"]
VERIFY = COVERAGE["VERIFY"]
CHECKER = runpy.run_path(str(Path(__file__).with_name("check-scalar-profile.py")))


def verify_qualification(work):
    policy = os.environ.get("NOCTIUM_SDK_POLICY", "sdk-development-v1")
    if policy not in {"sdk-development-v1", "sdk-strict-v1"}:
        raise ValueError("Unknown SDK qualification policy")
    coverage = COVERAGE["review"](work / "scalar-profile", live=True)
    if policy == "sdk-strict-v1" and any(COVERAGE["gaps"](coverage)):
        raise ValueError("missing SDK evidence for sdk-strict-v1")

    checked = VERIFY["checked"]
    checked(work / "scalar-profile/sdk-scalar-matrix.tsv",
            "d26499c1c3597c4fc2af77dc6eaf347a94977083edf213abf5b4f831a980c9f5")
    checked(work / "sdk-policy", hashlib.sha256((policy + "\n").encode()).hexdigest())
    rendered = VERIFY["RENDER"]["render_json"](coverage).encode()
    checked(work / "sdk-coverage.json", hashlib.sha256(rendered).hexdigest())
    for directory in (work, ROOT / "docs/development"):
        checked(directory / "sdk-boundaries.json", EDITION["BOUNDARY"]["REPORT"])

    # The live build writes WitnessSource under compiled/, not the proof replay's first/.
    registry = checked(work / "sdk-registry.json", coverage["registrySha256"])
    actual = COVERAGE["SDK"]["report"](work / "lean-registry.json", work / "compiled", work / "ctor")
    if actual != registry:
        raise ValueError("compiler output differs from the reviewed SDK registry")

    raw = checked(work / "operation.json", OPERATION_SHA256)
    report = coverage["reports"][COVERAGE["OP"]]["evidence"]
    CHECKER["reviewed_policy"](report, registry)
    operation = operation_profile(raw)
    CHECKER["check_operation"](report, operation)
    checked(work / (operation["operation"] + ".ts"), operation["bindingSha256"])
    return raw
