"""Replay the pair provider schedule and invocation journal."""
from pathlib import Path
import runpy
import sys

VERIFIER = runpy.run_path(str(Path(__file__).with_name("check-observer-export.py")))
MODEL = VERIFIER["MODEL"]
SOURCE = "proofs/SDKPairProvider.lean"
SOURCE_SHA256 = "2c604c00f0f080988af720e675e9753395fe8ad8eed2779127b8b2c9bde1d787"
FRAME = "proofs/SDKPairABI.lean"
FRAME_SHA256 = "471e37d18e1e6fc10b179cbd99edeebe6334edb68fb3f975e376c32279deaaf9"
SUPPORT = {
    "scripts/proofs/SDKPairProviderControls.lean":
        "496c2d3982c20ea17e5d8730f6e930bee129a0a6ee6be0b669d31f0b5b5f85a4",
    "proofs/SDKPairObservers.lean":
        "b33c0a8004d4d0b30f41d59a567619728516265936232d46e4af7d8cd01c5306",
    "proofs/SDKPairWitnessControl.lean":
        "09398d8d11c042ca2a9c3e553eb9d8588bfa93be81c4ec53290244f2e4194540",
    "scripts/proofs/SDKPairWitnessControl.lean":
        "b6ec726363525c80e48190e3321a92cf096123611e80d8bae4ef86651be9596f",
    "Noctium/Witness/Semantics.lean":
        "c777c11ec7259fbe749276dc78d9dc10458a0605d630eba48a8bcacd97eb2b03",
    "runtime/tests/pair_callback_identity.rs":
        "ffe76706a90524bf319475aee17f70ca9918f476e6efe51a980c4af75f1bf395",
}
RETAINED = "docs/development/sdk-pair-provider.json"
REPORT = "2179f20d0fa5b7e1e480a92928efb8124938192ac56b2d983f01deeb6c800032"
PROOFS = "54554b73f9011f7c71ba5e38f4c9af77e4b016c1921642b5127757838d525712"
OBSERVED = "e47619bc3cde1aaa801f2babaf9dd4c22cb5455bb8a91874f1a3ab3ca7a2c263"


def check_inputs():
    root = Path(__file__).resolve().parents[2]
    for path, digest in {SOURCE: SOURCE_SHA256, FRAME: FRAME_SHA256, RETAINED: REPORT, **SUPPORT}.items():
        VERIFIER["check"](root / path, digest)


def replay(directory, exporter):
    check_inputs()
    VERIFIER["check"](directory / "observed.jsonl", OBSERVED)
    VERIFIER["audit_report"](directory, exporter, module="proofs.SDKPairProvider",
                             stem="pair-provider", report_pin=REPORT,
                             model_pin=MODEL, proofs_pin=PROOFS)
    check_inputs()
    VERIFIER["check"](directory / "observed.jsonl", OBSERVED)


if __name__ == "__main__":
    if len(sys.argv) != 3:
        raise SystemExit("usage: check-sdk-pair-provider.py DIRECTORY LEANEXPORT")
    replay(Path(sys.argv[1]), sys.argv[2])
