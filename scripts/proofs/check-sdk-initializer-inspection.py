"""Audit the decoded constructor-to-inspection trace separately from release roles."""
from pathlib import Path
import runpy
import sys

VERIFIER = runpy.run_path(str(Path(__file__).with_name("check-observer-export.py")))
MODEL = VERIFIER["MODEL"]
SOURCE = "proofs/SDKInitializerInspection.lean"
SOURCE_SHA256 = "2685cd40ec845ac27815e0c264ce4ca3c4ef8fc2ac55602524e775b17e6fc03a"
RETAINED = "docs/development/sdk-initializer-inspection.json"
REPORT = "934ed3b15632fdbd5bf02411a8fa63eba3de217e73c1506232a727d40e124831"
PROOFS = "f89d537bac6b2d874cd6f1041fc494dad359fddfda7b954b50b9c3140b84bfef"


def replay(directory, exporter):
    root = Path(__file__).resolve().parents[2]
    VERIFIER["check"](root / SOURCE, SOURCE_SHA256)
    retained = root / RETAINED
    VERIFIER["check"](retained, REPORT)
    VERIFIER["audit_report"](directory, exporter, module="proofs.SDKInitializerInspection",
                             stem="initializer-inspection", report_pin=REPORT,
                             model_pin=MODEL, proofs_pin=PROOFS)
    VERIFIER["check"](retained, REPORT)


if __name__ == "__main__":
    if len(sys.argv) != 3:
        raise SystemExit("usage: check-sdk-initializer-inspection.py DIRECTORY LEANEXPORT")
    replay(Path(sys.argv[1]), sys.argv[2])
