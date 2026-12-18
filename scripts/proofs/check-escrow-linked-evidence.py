"""Replay the linked vault report or the separate AtomicPair candidate report."""
import argparse
from pathlib import Path
import runpy

REPORT = "fe311b28176d35aaa0ba4e094529e9a2a05be89fbdf134fe6d66f1f31933633b"
MODEL = "3161cada6d59c35be1776a7eabb803f99522c465c37af56ec7972cc6d56821b0"
PROOFS = "622c75b663e5214160fea8a571fd247a53cb91adf9659462413a1c6b8a65f14f"
ATOMIC_PAIR_CANDIDATE_REPORT = "342c7d3a6104e16a7e87064e82dc00eef551bce17f7137d908f6c2d5a7c590e6"
ATOMIC_PAIR_CANDIDATE_PROOFS = "24b722fe8553b4aa69210a938f3b298a615c20948e1d2cc16cd94589fd01c834"


def replay(directory: Path, exporter: str, *, atomic_pair: bool = False) -> None:
    verifier = runpy.run_path(str(Path(__file__).with_name("check-observer-export.py")))
    if atomic_pair:
        module, stem = "EscrowAtomicPairEvidence", "escrow-atomic-pair-evidence-candidate"
        report_pin, proofs_pin = ATOMIC_PAIR_CANDIDATE_REPORT, ATOMIC_PAIR_CANDIDATE_PROOFS
    else:
        module, stem = "EscrowLinkedEvidence", "escrow-linked-evidence"
        report_pin, proofs_pin = REPORT, PROOFS
    retained = Path(__file__).resolve().parents[2] / "docs/development" / (stem + ".json")
    verifier["check"](retained, report_pin)
    verifier["audit_report"](directory, exporter, module=module, stem=stem, report_pin=report_pin,
                             model_pin=MODEL, proofs_pin=proofs_pin)
    verifier["check"](retained, report_pin)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument("directory", type=Path, help="scratch directory containing report.json")
    parser.add_argument("exporter", metavar="LEANEXPORT")
    parser.add_argument("--atomic-pair", action="store_true", help="replay the separate eight-root candidate")
    args = parser.parse_args()
    replay(args.directory, args.exporter, atomic_pair=args.atomic_pair)
