"""Replay the certified mint pair against a separate pinned theorem closure."""
from pathlib import Path
import runpy
import sys

REPORT = "20fc4df49a9c00a1af8619bed61485dde023eec6073952e04438120b115f730e"
MODEL = "3161cada6d59c35be1776a7eabb803f99522c465c37af56ec7972cc6d56821b0"
PROOFS = "103ff3cbe6f60d142efd3d2a027c122b8f822ad78d95f42d7880bd86aa8b3536"


def replay(directory: Path, exporter: str) -> None:
    verifier = runpy.run_path(str(Path(__file__).with_name("check-observer-export.py")))
    retained = Path(__file__).resolve().parents[2] / "docs/development/mint-certified-evidence.json"
    verifier["check"](retained, REPORT)
    verifier["audit_report"](directory, exporter, module="MintCertifiedPairEvidence",
                             stem="mint-certified-evidence", report_pin=REPORT,
                             model_pin=MODEL, proofs_pin=PROOFS)
    verifier["check"](retained, REPORT)


if __name__ == "__main__":
    if len(sys.argv) != 3:
        raise SystemExit("usage: check-mint-certified-evidence.py DIRECTORY LEANEXPORT")
    replay(Path(sys.argv[1]), sys.argv[2])
