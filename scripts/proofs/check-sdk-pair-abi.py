"""Replay the projected pair codecs and witness route."""
from pathlib import Path
import runpy
import sys

VERIFIER = runpy.run_path(str(Path(__file__).with_name("check-observer-export.py")))
MODEL = VERIFIER["MODEL"]
SOURCE = "proofs/SDKPairABI.lean"
SOURCE_SHA256 = "6712cc329ff3fd3ad36285d8b59f4f39739e5eca78489877e6ae6117231f2276"
FRAME = "proofs/SDKPairArgumentsFrame.lean"
FRAME_SHA256 = "6528bde7d9ee5e0c3679ef4ebdaa574ffe261e46c269d3e5f69eccf09d4e248f"
SUPPORT = {
    "runtime/tests/pair_callback_identity.rs":
        "2bfa71f7120d67fab9d79edd556d62cfd252b5a93dd86afff8f93b1038dd5519",
    "proofs/SDKScalarABI.lean":
        "eb61cd8480d4fcf73d74517fa614fc7f3ebf0b9619910122f314e171242ad077",
    "Noctium/Verification/ImpactDecimal.lean":
        "ec28a7db165f042786a71b2188caa17ef82e53e49f4a1e699a08b02c7238237d",
    "scripts/proofs/SDKPairABI.lean":
        "9f2d4771ee6f8313166315140bc17e5ed6c3b6c19630d072376035f02ea0181d",
    "sdk/typescript/src/binding.ts":
        "bdb8bd040220ac2e5f48d7cd4b81ac23c51a16712312ff8bcba17059c1c7ff0e",
    "sdk/typescript/test/pair-abi.sh":
        "2d153b065bb22ac9d78cead8466457676314dacad2324a93e160a4334ebb8fb3",
    "sdk/typescript/test/generated/pair-abi.mjs":
        "f4fe4b12f91eee6f0657e0a50f534288a66a2d212085ba729f40dd8ed924b263",
}
RETAINED = "docs/development/sdk-pair-abi.json"
REPORT = "a22812e411315f5fd081283bf7d9468237880fdf136676257d571d4a792edec1"
PROOFS = "5aab60643d8eadd2ec7f00bca4fe7bd24e742aa01dfc4dfcd4ead574ed169fde"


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
