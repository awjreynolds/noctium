"""Replay the pair provider schedule and invocation journal."""
from pathlib import Path
import runpy
import sys

VERIFIER = runpy.run_path(str(Path(__file__).with_name("check-observer-export.py")))
MODEL = VERIFIER["MODEL"]
SOURCE = "proofs/SDKPairProvider.lean"
SOURCE_SHA256 = "66530eaa05489cd75e338385d5ecef46046ef19445c786ae03771e3997380982"
FRAME = "proofs/SDKPairABI.lean"
FRAME_SHA256 = "471e37d18e1e6fc10b179cbd99edeebe6334edb68fb3f975e376c32279deaaf9"
SUPPORT = {
    "proofs/SDKPairPending.lean":
        "36b620b83103bb54b9b10f768a18508576cb9eb6fec59be6bdfac665f5fb971d",
    "scripts/proofs/SDKPairPending.lean":
        "97f00d91c1f473127da2e6917518865f2d7662d7b9a0499721295b9a7fcac069",
    "runtime/src/control.rs":
        "3c2772f0f18e3000046a9601e764fdc7a959da7fa2f20e2822d7cc5af2caa49c",
    "runtime/src/aggregates.rs":
        "c48fecbaa19c65a009a26cd967cbb0f90ec40a3bbafdd80e7f8f92a7cee03d0c",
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
        "87302e1b4a6fa53dc728c9a0ca65869aa352250a9c78378bb3997f37aaa37dc1",
}
RETAINED = "docs/development/sdk-pair-provider.json"
REPORT = "f187b48a881a9e4bc3db0202947a0a00cc4262d748f2d2209a45891f4a68da59"
PROOFS = "4c2488816a513444224d3e865e84a3ecb87115ef450424f332d969381a34cc0f"
PENDING = "d19f3991dce1654309e133ef36596172539c7b81eeaa9ec87b29950af23328ff"
OBSERVED = "e47619bc3cde1aaa801f2babaf9dd4c22cb5455bb8a91874f1a3ab3ca7a2c263"


def check_inputs():
    root = Path(__file__).resolve().parents[2]
    for path, digest in {SOURCE: SOURCE_SHA256, FRAME: FRAME_SHA256, RETAINED: REPORT, **SUPPORT}.items():
        VERIFIER["check"](root / path, digest)


def replay(directory, exporter):
    check_inputs()
    VERIFIER["check"](directory / "observed.jsonl", OBSERVED)
    VERIFIER["check"](directory / "pending.jsonl", PENDING)
    VERIFIER["audit_report"](directory, exporter, module="proofs.SDKPairPending",
                             stem="pair-provider", report_pin=REPORT,
                             model_pin=MODEL, proofs_pin=PROOFS)
    check_inputs()
    VERIFIER["check"](directory / "observed.jsonl", OBSERVED)
    VERIFIER["check"](directory / "pending.jsonl", PENDING)


if __name__ == "__main__":
    if len(sys.argv) != 3:
        raise SystemExit("usage: check-sdk-pair-provider.py DIRECTORY LEANEXPORT")
    replay(Path(sys.argv[1]), sys.argv[2])
