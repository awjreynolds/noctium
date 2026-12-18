"""Replay the committed mint claim and membership release in a fresh kernel."""
from pathlib import Path
import runpy
import sys

REPORT = "200741f48c48c2c5ad32729136dfe6cc8694c5064aa0503f3bb43fe1455afb14"
MODEL = "3161cada6d59c35be1776a7eabb803f99522c465c37af56ec7972cc6d56821b0"
# Compile both committed release proof modules with Elab.async=false.
PROOFS = "3501a6d6cb65c1fe1c5b28f5d45cc13ada163c873ff54c0649fc1d30305b28f1"


def replay(directory: Path, exporter: str) -> None:
    verifier = runpy.run_path(str(Path(__file__).with_name("check-observer-export.py")))
    retained = Path(__file__).resolve().parents[2] / "docs/development/mint-committed-release-evidence.json"
    verifier["check"](retained, REPORT)
    verifier["audit_report"](directory, exporter, module="MintCommittedReleaseEvidence",
                             stem="mint-committed-release", report_pin=REPORT,
                             model_pin=MODEL, proofs_pin=PROOFS)
    verifier["check"](retained, REPORT)


if __name__ == "__main__":
    if len(sys.argv) != 3:
        raise SystemExit("usage: check-mint-committed-release-evidence.py DIRECTORY LEANEXPORT")
    replay(Path(sys.argv[1]), sys.argv[2])
