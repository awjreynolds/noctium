"""Audit the decoded constructor-to-inspection trace separately from release roles."""
from pathlib import Path
import runpy
import sys

VERIFIER = runpy.run_path(str(Path(__file__).with_name("check-observer-export.py")))
MODEL = VERIFIER["MODEL"]
SOURCE = "proofs/SDKInitializerInspection.lean"
SOURCE_SHA256 = "0950e092f6254a32b40d00209f57d634083cb239ae3db4e8852446bb8d795c79"
RETAINED = "docs/development/sdk-initializer-inspection.json"
REPORT = "deb4a1b2b2f231984269fdc39235395b9f0055435feb44a0199b6c785034253a"
PROOFS = "217cdeaafb04779e9bcee545e49d1a604960360e92efff85895fcd19646cc00c"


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
