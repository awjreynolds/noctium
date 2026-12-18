"""Replay the Foundation supplement under pins independent of the source profiles."""
from pathlib import Path
import runpy
import sys

REPORT = "74e037ac33a27eeeec93f64db09c9df267a806c0376814eff1924137f8ad0a34"
MODEL = "3161cada6d59c35be1776a7eabb803f99522c465c37af56ec7972cc6d56821b0"
PROOFS = "966940d3b0997bb0e640c2a2b954f57a8415f941b81e55db12924d7da67185df"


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
