"""Audit the inspection codec theorems against the reviewed compiler output."""
import argparse
from pathlib import Path
import runpy

HERE = Path(__file__).resolve().parent
VERIFIER = runpy.run_path(str(HERE / "check-observer-export.py"))
MODEL = VERIFIER["MODEL"]
SOURCE = "proofs/SDKInspectABI.lean"
SOURCE_SHA256 = "5535c4f39bc30debf12f251b897c6bc7241dd774c53a3cb8b4f5e47ba7c212a4"
FRAME = "tests/ConstructorPreflight.lean"
FRAME_SHA256 = "79982e251aa13c526f827a5a74a160e368745ef0f82ffa1bd76cb42ca3b9834c"
RETAINED = "docs/development/sdk-inspect-abi.json"
REPORT = "59fbe6ade863266c24905b37f10d12d859f67a37df29673d1b0221e6eda8696a"
PROOFS = "7d3f6b9bf1a90accbef045ade5949289c040ecba824f9288a4b222177a3490b5"
ARTIFACTS = {
    "ConstructorPreflight.inspect.impact.json": "050ded6635fe3301e990bb6419c66ab9a0fbb1ba8759ebca7f01cd5764644a8c",
    "ConstructorPreflight.inspect.zkir": "74ffd144ea778c893ddbd5168957931fd49a319eeb81a1e3350fa5994bc5f522",
    "bindings/typescript/ConstructorPreflight.inspect.ts": "e64b678a7ae7229fd3f7a122ae937b61868a478c69379456413cef223e804562",
    "noctium.json": "3582ddbaf3d85a14bd6fd8dd2ede050a44491a99f6f77a2793e295f664dab259"
}
SUPPORT = {
    "proofs/SDKConstructorInspectOperation.lean": "0d4019facfd6b72d99053a64ac0b8b50b3cc01c5adf9fb3a037eaaada38efbea",
    "proofs/SDKConstructorInspectBridge.lean": "0bfd5d84a9ab399741ff7d666a946309195243a3de0f5f27ee8be46916fe438d",
    "proofs/SDKConstructorInspectVerification.lean": "f9ab940249adc499759d1495123e8681f78fa869e66f32073119039ca08322c4",
    "proofs/SDKInitializerRelation.lean": "633cc7c19f3f778eb1fd3e5f78f69bdc01055cab07dcf6d0593a09bc53287664",
    "Noctium/Verification/ImpactDecimal.lean": "ec28a7db165f042786a71b2188caa17ef82e53e49f4a1e699a08b02c7238237d",
    "scripts/proofs/SDKInspectABI.lean": "9320469f0c9322f3bf6cc95f17252b0575f3648fd863ef111a003ae76b9d0789",
    "scripts/proofs/build-sdk-inspect-client.sh": "740dadec1e8be7d6da9e0934a8dd515f9323fe382b456695cfb01cb670437aeb",
    "scripts/proofs/sdk-inspect-abi.mjs": "192fd88a59f12307c710282258a5844fc91ee0873e10816668eca583c9e690c9",
    "scripts/proofs/check-sdk-inspect-frames.py": "673817b4b21678ea592a7e7895a3f1d76cc85ec36afaff60acdb7bedbd7eab3e",
    "scripts/proofs/check-sdk-inspect-runtime.sh": "c4a159db2c5202ef52ce28f6299030b11e7c4474dcb4b1693db620a3d29b8115",
    "sdk/typescript/test/generated/constructor-frames.mjs": "79bfb902ad8bcd6b189cc6cdac0a280acb4c6870b3394781a76d9e85b4aa0c4d",
    "runtime/tests/constructor_preflight.rs": "86e0bd2fb1a8fc8f555899a5712db577f6d46b96753723a2806bc84504a44f40",
    "sdk/typescript/src/binding.ts": "cf25f6f0013e0ce922b30c1cae8dfc6980ec1286eb55137cda19840bc63daae2",
    "sdk/typescript/src/index.ts": "565551aab7d663b58fec68934759e7357e313985d0d4705d460b55bfad009b3a"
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
