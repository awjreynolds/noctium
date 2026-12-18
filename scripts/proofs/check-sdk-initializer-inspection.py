"""Audit the decoded constructor-to-inspection trace separately from release roles."""
from pathlib import Path
import runpy
import sys

REPORT = "7b194e0664241d7a147df07b33c44b3d8662b25696ea108b1bb5cd19ec152e91"
PROOFS = "ce2cab68b8b234aca81da59daf79343b2ebbcf427f8b3ea780c7870ea5be8be7"


def replay(directory, exporter):
    verifier = runpy.run_path(str(Path(__file__).with_name("check-observer-export.py")))
    retained = Path(__file__).resolve().parents[2] / "docs/development/sdk-initializer-inspection.json"
    verifier["check"](retained, REPORT)
    verifier["audit_report"](directory, exporter, module="proofs.SDKInitializerInspection",
                             stem="initializer-inspection", report_pin=REPORT,
                             model_pin=verifier["MODEL"], proofs_pin=PROOFS)
    verifier["check"](retained, REPORT)


if __name__ == "__main__":
    if len(sys.argv) != 3:
        raise SystemExit("usage: check-sdk-initializer-inspection.py DIRECTORY LEANEXPORT")
    replay(Path(sys.argv[1]), sys.argv[2])
