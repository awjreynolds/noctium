"""Replay the scalar host projection, ordered frame and decoded native theorem."""

from pathlib import Path
import runpy
import sys

WRAPPER = runpy.run_path(str(Path(__file__).with_name("check-sdk-scalar-source-reconstruction.py")))
VERIFIER = WRAPPER["VERIFIER"]
REPORT = "6948d38b1ee918d76876bccd714851b236eb03259ddda480e61cd5db8865c9d3"
PROOFS = "dc9fd4c13a9d5cc7ca4aa84be9a02438eb6e037ba4a7b2743d0acce05417f84c"
INPUTS = {
    "proofs/SDKScalarHostInputs.lean":
        "c093c4031ab42b620611cb0f56baca2e96db17dc581025efdc39cbe7011005da",
    "scripts/proofs/SDKScalarHostInputs.lean":
        "759cc1d95e2d89fe02ab48fe8d28e8af2bf423a15614cbaad376a67c4b1d3e85",
    "docs/development/sdk-scalar-host-inputs.json": REPORT,
    "proofs/SDKScalarABI.lean":
        "e51dc9b07b00d1fc076d29d91872f57a8b489ceda4e259929cb8e5cb984e3fe8",
    "scripts/proofs/SDKScalarABI.lean":
        "2de26526ad054cefd767ea9060f1955177d0b2b2ceb66358b77f92731dc9e62e",
    "Noctium/Verification/ImpactDecimal.lean":
        "ec28a7db165f042786a71b2188caa17ef82e53e49f4a1e699a08b02c7238237d",
    "sdk/typescript/src/binding.ts":
        "1090323ff7450c939b42cd9e0ab9504fe53d064e46ae90e0f7825b9650f40b4a",
    "sdk/typescript/src/index.ts":
        "65b2d9d7c5bd2114cdad2afcc6a35793d067a914acb7039138bf71754da071d9",
    "sdk/typescript/test/scalar-host-inputs.mjs":
        "da54f602527e8f3af1e913791d156aa338505d355602351067b997465e84f7fa",
}

MODEL = VERIFIER["MODEL"]
SCOPE = "scalar-host-inputs"
SOURCE = "proofs/SDKScalarHostInputs.lean"
SOURCE_SHA256 = INPUTS[SOURCE]
RETAINED = "docs/development/sdk-scalar-host-inputs.json"
OPERATION = WRAPPER["OPERATION"]
FRAME, FRAME_SHA256 = WRAPPER["FRAME"], WRAPPER["FRAME_SHA256"]
EDITION = WRAPPER["EDITION"]
SUPPORT = {
    EDITION: WRAPPER["SUPPORT"][EDITION],
    **{path: pin for path, pin in INPUTS.items() if path not in (SOURCE, RETAINED)},
}


def check_inputs(root):
    for path, digest in {SOURCE: SOURCE_SHA256, FRAME: FRAME_SHA256, RETAINED: REPORT, **SUPPORT}.items():
        VERIFIER["check"](root / path, digest)


def replay(directory, exporter):
    root = Path(__file__).resolve().parents[2]
    check_inputs(root)
    VERIFIER["audit_report"](
        directory, exporter, module="proofs.SDKScalarHostInputs", stem="scalar-host-inputs",
        report_pin=REPORT, model_pin=VERIFIER["MODEL"], proofs_pin=PROOFS,
    )
    check_inputs(root)


if __name__ == "__main__":
    if len(sys.argv) != 3:
        raise SystemExit("usage: check-sdk-scalar-host-inputs.py DIRECTORY LEANEXPORT")
    replay(Path(sys.argv[1]), sys.argv[2])
