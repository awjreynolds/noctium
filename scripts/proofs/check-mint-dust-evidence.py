"""Replay the funded mint DUST observations in a separate pinned kernel export."""
from pathlib import Path
import runpy
import sys

REPORT = "68ce1d0989d6f76be68592544ba722be183f583ba71b0c66f331bc9228214914"
MODEL = "3161cada6d59c35be1776a7eabb803f99522c465c37af56ec7972cc6d56821b0"
# Lean private names depend on the module path. Compile from the repository
# root as proofs/ConfidentialTokenMintDustObserver.lean with Elab.async=false.
PROOFS = "6b33e361c41ff0881051bd408409ec44384532098a558f725a208d5c9f5490e8"


def replay(directory: Path, exporter: str) -> None:
    verifier = runpy.run_path(str(Path(__file__).with_name("check-observer-export.py")))
    retained = Path(__file__).resolve().parents[2] / "docs/development/mint-dust-evidence.json"
    verifier["check"](retained, REPORT)
    verifier["audit_report"](directory, exporter, module="MintDustEvidence", stem="mint-dust",
                             report_pin=REPORT, model_pin=MODEL, proofs_pin=PROOFS)
    verifier["check"](retained, REPORT)


if __name__ == "__main__":
    if len(sys.argv) != 3:
        raise SystemExit("usage: check-mint-dust-evidence.py DIRECTORY LEANEXPORT")
    replay(Path(sys.argv[1]), sys.argv[2])
