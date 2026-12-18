"""Audit the decoded constructor-to-inspection trace separately from release roles."""
from pathlib import Path
import runpy
import sys

VERIFIER = runpy.run_path(str(Path(__file__).with_name("check-observer-export.py")))
MODEL = VERIFIER["MODEL"]
SOURCE = "proofs/SDKInitializerInspection.lean"
SOURCE_SHA256 = "679ccb9459899c829baeb0e1df9adb00cf4019a3d0de9492ec4d3cf06392fbef"
RETAINED = "docs/development/sdk-initializer-inspection.json"
REPORT = "deb4a1b2b2f231984269fdc39235395b9f0055435feb44a0199b6c785034253a"
PROOFS = "92c8775e7751328641fba154291409e13ed714eaa13aa21834fa57c3334b4209"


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
