"""Replay the projected pair codecs and witness route."""
from pathlib import Path
import runpy
import sys

VERIFIER = runpy.run_path(str(Path(__file__).with_name("check-observer-export.py")))
MODEL = VERIFIER["MODEL"]
SOURCE = "proofs/SDKPairABI.lean"
SOURCE_SHA256 = "471e37d18e1e6fc10b179cbd99edeebe6334edb68fb3f975e376c32279deaaf9"
FRAME = "proofs/SDKPairArgumentsFrame.lean"
FRAME_SHA256 = "6528bde7d9ee5e0c3679ef4ebdaa574ffe261e46c269d3e5f69eccf09d4e248f"
SUPPORT = {
    "runtime/tests/pair_callback_identity.rs":
        "87302e1b4a6fa53dc728c9a0ca65869aa352250a9c78378bb3997f37aaa37dc1",
    "proofs/SDKScalarABI.lean":
        "e51dc9b07b00d1fc076d29d91872f57a8b489ceda4e259929cb8e5cb984e3fe8",
    "Noctium/Verification/ImpactDecimal.lean":
        "ec28a7db165f042786a71b2188caa17ef82e53e49f4a1e699a08b02c7238237d",
    "scripts/proofs/SDKPairABI.lean":
        "9f2d4771ee6f8313166315140bc17e5ed6c3b6c19630d072376035f02ea0181d",
    "sdk/typescript/src/binding.ts":
        "1090323ff7450c939b42cd9e0ab9504fe53d064e46ae90e0f7825b9650f40b4a",
    "sdk/typescript/test/pair-abi.sh":
        "2d153b065bb22ac9d78cead8466457676314dacad2324a93e160a4334ebb8fb3",
    "sdk/typescript/test/generated/pair-abi.mjs":
        "177dd769d980916227349a710c735149833108ba789a6e93084fa7a64232cd99",
}
RETAINED = "docs/development/sdk-pair-abi.json"
REPORT = "a22812e411315f5fd081283bf7d9468237880fdf136676257d571d4a792edec1"
PROOFS = "0473fad5b46ed1519d1aab653aecf4535f034c84ba2e86d6a24c05f72ada07fd"


def check_inputs():
    root = Path(__file__).resolve().parents[2]
    for path, digest in {SOURCE: SOURCE_SHA256, FRAME: FRAME_SHA256, RETAINED: REPORT, **SUPPORT}.items():
        VERIFIER["check"](root / path, digest)


def replay(directory, exporter):
    check_inputs()
    VERIFIER["audit_report"](directory, exporter, module="proofs.SDKPairABI",
                             stem="pair-abi", report_pin=REPORT,
                             model_pin=MODEL, proofs_pin=PROOFS)
    check_inputs()


if __name__ == "__main__":
    if len(sys.argv) != 3:
        raise SystemExit("usage: check-sdk-pair-abi.py DIRECTORY LEANEXPORT")
    replay(Path(sys.argv[1]), sys.argv[2])
