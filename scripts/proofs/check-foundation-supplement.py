"""Replay the Foundation supplement under pins independent of the source profiles."""
from pathlib import Path
import runpy
import sys

REPORT = "62bc2326487dc4efc2a3018ae0dc8ffb14369bc0143348b282f28094f50a36c1"
MODEL = "3161cada6d59c35be1776a7eabb803f99522c465c37af56ec7972cc6d56821b0"
PROOFS = "8a7ebae7af267c4c6a5707ca2a6eabd8e56983bd48a33ee5f372041860a7e6b3"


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
