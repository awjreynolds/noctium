"""Replay the mint membership guard refusals in a separate pinned kernel export."""
from pathlib import Path
import runpy
import sys

REPORT = "075e648de97d8aa5c115709f4a548f77f7a31ee65c20e334029e3bf43f567f00"
MODEL = "3161cada6d59c35be1776a7eabb803f99522c465c37af56ec7972cc6d56821b0"
PROOFS = "f2c0f60310a18583f30669245b99fd2a4464099fadaef40bad4f8c70722df521"


def replay(directory: Path, exporter: str) -> None:
    verifier = runpy.run_path(str(Path(__file__).with_name("check-observer-export.py")))
    retained = Path(__file__).resolve().parents[2] / "docs/development/mint-membership-evidence.json"
    verifier["check"](retained, REPORT)
    verifier["audit_report"](directory, exporter, module="MintMembershipEvidence", stem="mint-membership",
                             report_pin=REPORT, model_pin=MODEL, proofs_pin=PROOFS)
    verifier["check"](retained, REPORT)


if __name__ == "__main__":
    if len(sys.argv) != 3:
        raise SystemExit("usage: check-mint-membership-evidence.py DIRECTORY LEANEXPORT")
    replay(Path(sys.argv[1]), sys.argv[2])
