"""Replay the mint membership guards and refusal diagnostics in a separate pinned kernel export."""
from pathlib import Path
import runpy
import sys

REPORT = "0f81d7406a360dc72e48187e71afe29f8b1b12a85a8389fcc651638d65e5f2c2"
MODEL = "3161cada6d59c35be1776a7eabb803f99522c465c37af56ec7972cc6d56821b0"
PROOFS = "11fe0aeca50b46faa811eb8df23950d198cf4ce015f188990fbd20a3f7f55d00"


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
