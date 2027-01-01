"""Replay the scalar host projection, ordered frame and decoded native theorem."""

from pathlib import Path
import runpy
import sys

WRAPPER = runpy.run_path(str(Path(__file__).with_name("check-sdk-scalar-source-reconstruction.py")))
VERIFIER = WRAPPER["VERIFIER"]
REPORT = "6ee03fe61132236bd7afe6e377a46850eb46751c0dfb7280a72df1e9ce9bc7da"
PROOFS = "4ab4ee6ceee3b042e7f8a8e64dfec8e8f3bfd23afef45529f27429787f57f5e2"
INPUTS = {
    "proofs/SDKScalarHostInputs.lean":
        "9e50da64aac3051771a6f343944f9d550d6f3145142d1836a14023085220a4fb",
    "scripts/proofs/SDKScalarHostInputs.lean":
        "759cc1d95e2d89fe02ab48fe8d28e8af2bf423a15614cbaad376a67c4b1d3e85",
    "docs/development/sdk-scalar-host-inputs.json": REPORT,
    "proofs/SDKScalarABI.lean":
        "eb61cd8480d4fcf73d74517fa614fc7f3ebf0b9619910122f314e171242ad077",
    "scripts/proofs/SDKScalarABI.lean":
        "f5b1f15e0a8de8d049c29a896c6fc63deef8de9ea0ca5c70763c3d3a3bbacbd2",
    "Noctium/Verification/ImpactDecimal.lean":
        "ec28a7db165f042786a71b2188caa17ef82e53e49f4a1e699a08b02c7238237d",
    "sdk/typescript/src/binding.ts":
        "219d074317952494ab0b52a0a64fcd5e2001171f785883e9b03dd753c31bc4e1",
    "sdk/typescript/src/index.ts":
        "799bf9d01030330e8a9fc29b6c921d2d2d79eaf9dce7fba759072d8046271998",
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
