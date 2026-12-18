"""Replay the Foundation supplement under pins independent of the source profiles."""
from pathlib import Path
import runpy
import sys

REPORT = "f5f8a9f49276701c57b54f53a76d03c93c88d7191a0d6483965632c1fd368211"
MODEL = "3161cada6d59c35be1776a7eabb803f99522c465c37af56ec7972cc6d56821b0"
PROOFS = "6649c9b101c16df12a868c754f1b70caccb8d291b7c9405de3c9a53a1071529d"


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
