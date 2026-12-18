"""Replay the linked vault and committed-pair roots against their own pins."""
from pathlib import Path
import runpy
import sys

REPORT = "fe311b28176d35aaa0ba4e094529e9a2a05be89fbdf134fe6d66f1f31933633b"
MODEL = "3161cada6d59c35be1776a7eabb803f99522c465c37af56ec7972cc6d56821b0"
PROOFS = "622c75b663e5214160fea8a571fd247a53cb91adf9659462413a1c6b8a65f14f"


def replay(directory: Path, exporter: str) -> None:
    verifier = runpy.run_path(str(Path(__file__).with_name("check-observer-export.py")))
    retained = Path(__file__).resolve().parents[2] / "docs/development/escrow-linked-evidence.json"
    verifier["check"](retained, REPORT)
    verifier["audit_report"](directory, exporter, module="EscrowLinkedEvidence",
                             stem="escrow-linked-evidence", report_pin=REPORT,
                             model_pin=MODEL, proofs_pin=PROOFS)
    verifier["check"](retained, REPORT)


if __name__ == "__main__":
    if len(sys.argv) != 3:
        raise SystemExit("usage: check-escrow-linked-evidence.py DIRECTORY LEANEXPORT")
    replay(Path(sys.argv[1]), sys.argv[2])
