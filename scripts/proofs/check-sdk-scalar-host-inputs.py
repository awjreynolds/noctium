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
        "9e50da64aac3051771a6f343944f9d550d6f3145142d1836a14023085220a4fb",
    "scripts/proofs/SDKScalarHostInputs.lean":
        "759cc1d95e2d89fe02ab48fe8d28e8af2bf423a15614cbaad376a67c4b1d3e85",
    "docs/development/sdk-scalar-host-inputs.json": REPORT,
    "proofs/SDKScalarABI.lean":
        "eb61cd8480d4fcf73d74517fa614fc7f3ebf0b9619910122f314e171242ad077",
    "scripts/proofs/SDKScalarABI.lean":
        "0dcd7a83e466776316235cb8900dbeb5d3c81ecad9b831bbd27c198a91421b98",
    "Noctium/Verification/ImpactDecimal.lean":
        "ec28a7db165f042786a71b2188caa17ef82e53e49f4a1e699a08b02c7238237d",
    "sdk/typescript/src/binding.ts":
        "cf25f6f0013e0ce922b30c1cae8dfc6980ec1286eb55137cda19840bc63daae2",
    "sdk/typescript/src/index.ts":
        "565551aab7d663b58fec68934759e7357e313985d0d4705d460b55bfad009b3a",
    "sdk/typescript/test/scalar-host-inputs.mjs":
        "502bd66d2683870a5a2c430e77965e17c2ee7a733ccb117de42b26c787e6f0a7",
}

MODEL = VERIFIER["MODEL"]
SCOPE = "scalar-host-inputs"
SOURCE = "proofs/SDKScalarHostInputs.lean"
SOURCE_SHA256 = INPUTS[SOURCE]
RETAINED = "docs/development/sdk-scalar-host-inputs.json"
OPERATION = WRAPPER["OPERATION"]
FRAME, FRAME_SHA256 = WRAPPER["FRAME"], WRAPPER["FRAME_SHA256"]
SUPPORT = {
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
