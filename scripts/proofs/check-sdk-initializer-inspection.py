"""Audit the decoded constructor-to-inspection trace separately from release roles."""
from pathlib import Path
import runpy
import sys

VERIFIER = runpy.run_path(str(Path(__file__).with_name("check-observer-export.py")))
MODEL = VERIFIER["MODEL"]
SOURCE = "proofs/SDKInitializerInspection.lean"
SOURCE_SHA256 = "4888300f08eb40bd2c4bb460c7bc5b09e7055cedd7a11df0548119603b658e56"
RETAINED = "docs/development/sdk-initializer-inspection.json"
REPORT = "7b194e0664241d7a147df07b33c44b3d8662b25696ea108b1bb5cd19ec152e91"
PROOFS = "ce2cab68b8b234aca81da59daf79343b2ebbcf427f8b3ea780c7870ea5be8be7"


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
