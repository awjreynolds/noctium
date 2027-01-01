"""Audit the inspection codec theorems against the reviewed compiler output."""
import argparse
from pathlib import Path
import runpy

HERE = Path(__file__).resolve().parent
VERIFIER = runpy.run_path(str(HERE / "check-observer-export.py"))
MODEL = VERIFIER["MODEL"]
SOURCE = "proofs/SDKInspectABI.lean"
SOURCE_SHA256 = "5535c4f39bc30debf12f251b897c6bc7241dd774c53a3cb8b4f5e47ba7c212a4"
FRAME = "contracts/ConstructorPreflight.lean"
FRAME_SHA256 = "dd5f231ee0c348e788dc4d69b1f3fe44de4d1d407eb362625a2819157e5c8681"
RETAINED = "docs/development/sdk-inspect-abi.json"
REPORT = "59fbe6ade863266c24905b37f10d12d859f67a37df29673d1b0221e6eda8696a"
PROOFS = "8e59e9eac5de3ea10a1b81682c1eaf532efe8cc2f93f67082e1c7aeadee1ab97"
ARTIFACTS = {
    "ConstructorPreflight.inspect.impact.json": "25afc511782450e97bd0bae1c6f48a656cd4d537408cd210960326409c2f0466",
    "ConstructorPreflight.inspect.zkir": "74ffd144ea778c893ddbd5168957931fd49a319eeb81a1e3350fa5994bc5f522",
    "bindings/typescript/ConstructorPreflight.inspect.ts": "197878e858d6de48e02fe6ad27c16e64da52047b69f96548caee45e93a01634a",
    "noctium.json": "abae30c0595ddcbc5837136934261f98e17d0a5ab1372f1e1bc418e63ecfd3a1"
}
SUPPORT = {
    "proofs/SDKConstructorInspectOperation.lean": "0d4019facfd6b72d99053a64ac0b8b50b3cc01c5adf9fb3a037eaaada38efbea",
    "proofs/SDKConstructorInspectBridge.lean": "0bfd5d84a9ab399741ff7d666a946309195243a3de0f5f27ee8be46916fe438d",
    "proofs/SDKConstructorInspectVerification.lean": "a1ee5268b623873f717ff468eb58d8ca28ecd3ea476bf06f43329d2d77afc653",
    "proofs/SDKInitializerRelation.lean": "fac27813e0709863f66d74e3241af5d06943da06e9cd376293f38825e7d54b77",
    "Noctium/Verification/ImpactDecimal.lean": "ec28a7db165f042786a71b2188caa17ef82e53e49f4a1e699a08b02c7238237d",
    "scripts/proofs/SDKInspectABI.lean": "9320469f0c9322f3bf6cc95f17252b0575f3648fd863ef111a003ae76b9d0789",
    "scripts/proofs/build-sdk-inspect-client.sh": "740dadec1e8be7d6da9e0934a8dd515f9323fe382b456695cfb01cb670437aeb",
    "scripts/proofs/sdk-inspect-abi.mjs": "192fd88a59f12307c710282258a5844fc91ee0873e10816668eca583c9e690c9",
    "scripts/proofs/check-sdk-inspect-frames.py": "673817b4b21678ea592a7e7895a3f1d76cc85ec36afaff60acdb7bedbd7eab3e",
    "scripts/proofs/check-sdk-inspect-runtime.sh": "c4a159db2c5202ef52ce28f6299030b11e7c4474dcb4b1693db620a3d29b8115",
    "sdk/typescript/test/generated/constructor-frames.mjs": "79bfb902ad8bcd6b189cc6cdac0a280acb4c6870b3394781a76d9e85b4aa0c4d",
    "runtime/tests/constructor_preflight.rs": "496efa2f098a898c0aab855ab8c8aceb1088e877cc983704e860c0eb38d3a7ad",
    "sdk/typescript/src/binding.ts": "bdb8bd040220ac2e5f48d7cd4b81ac23c51a16712312ff8bcba17059c1c7ff0e",
    "sdk/typescript/src/index.ts": "799bf9d01030330e8a9fc29b6c921d2d2d79eaf9dce7fba759072d8046271998"
}


def check_inputs(root, compiler):
    for path, pin in {SOURCE: SOURCE_SHA256, FRAME: FRAME_SHA256, RETAINED: REPORT, **SUPPORT}.items():
        VERIFIER["check"](root / path, pin)
    for path, pin in ARTIFACTS.items():
        VERIFIER["check"](compiler / path, pin)


def replay(directory, exporter, compiler):
    root = HERE.parents[1]
    check_inputs(root, compiler)
    runpy.run_path(str(HERE / "check-sdk-inspect-frames.py"))["check"](directory / "lean.jsonl")
    VERIFIER["audit_report"](directory, exporter, module="proofs.SDKInspectABI",
                             stem="inspect-abi", report_pin=REPORT, model_pin=MODEL, proofs_pin=PROOFS)
    check_inputs(root, compiler)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument("directory", type=Path)
    parser.add_argument("exporter")
    parser.add_argument("compiler", type=Path)
    args = parser.parse_args()
    replay(args.directory, args.exporter, args.compiler)
