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
    "ConstructorPreflight.inspect.impact.json": "2a3fffcb67e6bb6a2d256ec726bd92a4b61f1a40580e1cf40a723441ef869998",
    "ConstructorPreflight.inspect.zkir": "4a98441e53bda302bad87ff66cfd8073077708cacabd74491f90a8df4a80fba0",
    "bindings/typescript/ConstructorPreflight.inspect.ts": "e64b678a7ae7229fd3f7a122ae937b61868a478c69379456413cef223e804562",
    "noctium.json": "7fd3d47b57219e1bbbb7a3f7bec265612459e068d8dc5664a2426b683b449cf2"
}
SUPPORT = {
    "proofs/SDKConstructorInspectOperation.lean": "0d4019facfd6b72d99053a64ac0b8b50b3cc01c5adf9fb3a037eaaada38efbea",
    "proofs/SDKConstructorInspectBridge.lean": "0bfd5d84a9ab399741ff7d666a946309195243a3de0f5f27ee8be46916fe438d",
    "proofs/SDKConstructorInspectVerification.lean": "942a2d9d2f23fa13c7beb6cb2add5849ddf7e2535ad32f1f85152ff375aa4e52",
    "proofs/SDKInitializerRelation.lean": "987da8d77dccb7a86c94560549ae3a54fda6f6bb1b621f09d93753212cc493d4",
    "Noctium/Verification/ImpactDecimal.lean": "ec28a7db165f042786a71b2188caa17ef82e53e49f4a1e699a08b02c7238237d",
    "scripts/proofs/SDKInspectABI.lean": "9320469f0c9322f3bf6cc95f17252b0575f3648fd863ef111a003ae76b9d0789",
    "scripts/proofs/build-sdk-inspect-client.sh": "740dadec1e8be7d6da9e0934a8dd515f9323fe382b456695cfb01cb670437aeb",
    "scripts/proofs/sdk-inspect-abi.mjs": "192fd88a59f12307c710282258a5844fc91ee0873e10816668eca583c9e690c9",
    "scripts/proofs/check-sdk-inspect-frames.py": "673817b4b21678ea592a7e7895a3f1d76cc85ec36afaff60acdb7bedbd7eab3e",
    "scripts/proofs/check-sdk-inspect-runtime.sh": "73a8b263e33e9440cf4a0d671986ba8a5896676b2e71d42011d348b1e60c058a",
    "sdk/typescript/test/generated/constructor-frames.mjs": "79bfb902ad8bcd6b189cc6cdac0a280acb4c6870b3394781a76d9e85b4aa0c4d",
    "runtime/tests/constructor_preflight.rs": "ca3c4a2380a4d7f53ab80ee93ffbc301ef1c9cb6fb1a49dc535672842e028525",
    "sdk/typescript/src/binding.ts": "1090323ff7450c939b42cd9e0ab9504fe53d064e46ae90e0f7825b9650f40b4a",
    "sdk/typescript/src/index.ts": "65b2d9d7c5bd2114cdad2afcc6a35793d067a914acb7039138bf71754da071d9"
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
