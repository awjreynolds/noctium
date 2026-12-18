"""Replay the Foundation supplement under pins independent of the source profiles."""
from pathlib import Path
import runpy
import sys

REPORT = "bd8a1fc4c935c0f8574b3b8b8d330905f2c2a7c2ff1731876bfacdfed21f2a77"
MODEL = "3161cada6d59c35be1776a7eabb803f99522c465c37af56ec7972cc6d56821b0"
PROOFS = "e27cdb7ca7075480d05a594440464f381ea731a502e40a48a5f13bb9328947da"


def replay(directory: Path, exporter: str) -> None:
    verifier = runpy.run_path(str(Path(__file__).with_name("check-observer-export.py")))
    retained = Path(__file__).resolve().parents[2] / "docs/development/foundation-supplement.json"
    verifier["check"](retained, REPORT)
    verifier["audit_report"](directory, exporter, module="FoundationSupplementEvidence",
                             stem="foundation-supplement", report_pin=REPORT,
                             model_pin=MODEL, proofs_pin=PROOFS)
    verifier["check"](retained, REPORT)


if __name__ == "__main__":
    if len(sys.argv) != 3:
        raise SystemExit("usage: check-foundation-supplement.py DIRECTORY LEANEXPORT")
    replay(Path(sys.argv[1]), sys.argv[2])
