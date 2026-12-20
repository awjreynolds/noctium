"""Replay the scalar body and wrapper correspondence in a separate kernel."""

from pathlib import Path
import runpy
import sys

WRAPPER = runpy.run_path(str(Path(__file__).with_name("check-sdk-scalar-source-reconstruction.py")))
VERIFIER = WRAPPER["VERIFIER"]
REPORT = "d10a1af547b26eccd2f3b5d286e11fc58a429f36f1b95ef60db11404ca6c2e63"
PROOFS = "1bfc05a3e8969f25100686e9e8f4e66a466607465c0ca5ef22805bfeb4003e23"
INPUTS = {
    "proofs/SDKScalarBody.lean":
        "55d2f2f6099b40ef4ab18c6339fa922b4bcb9bc26c8311ce2618e824f74ad49d",
    "scripts/proofs/SDKScalarBody.lean":
        "560c8047557923c94bdbce76965f44932ef8d660f3cfcf5b3c53c1c49f75c14c",
    "docs/development/sdk-scalar-body.json": REPORT,
}

MODEL = VERIFIER["MODEL"]
SCOPE = "scalar-body"
SOURCE = "proofs/SDKScalarBody.lean"
SOURCE_SHA256 = INPUTS[SOURCE]
RETAINED = "docs/development/sdk-scalar-body.json"
OPERATION = WRAPPER["OPERATION"]
FRAME, FRAME_SHA256 = WRAPPER["FRAME"], WRAPPER["FRAME_SHA256"]
EDITION = WRAPPER["EDITION"]
SUPPORT = {
    **WRAPPER["SUPPORT"],
    WRAPPER["SOURCE"]: WRAPPER["SOURCE_SHA256"],
    WRAPPER["RETAINED"]: WRAPPER["REPORT"],
    **{path: pin for path, pin in INPUTS.items() if path not in (SOURCE, RETAINED)},
}


def check_inputs(root):
    for path, digest in {SOURCE: SOURCE_SHA256, FRAME: FRAME_SHA256, RETAINED: REPORT, **SUPPORT}.items():
        VERIFIER["check"](root / path, digest)


def replay(directory, exporter):
    root = Path(__file__).resolve().parents[2]
    check_inputs(root)
    VERIFIER["audit_report"](
        directory, exporter, module="proofs.SDKScalarBody", stem="scalar-body",
        report_pin=REPORT, model_pin=VERIFIER["MODEL"], proofs_pin=PROOFS,
    )
    check_inputs(root)


if __name__ == "__main__":
    if len(sys.argv) != 3:
        raise SystemExit("usage: check-sdk-scalar-body.py DIRECTORY LEANEXPORT")
    replay(Path(sys.argv[1]), sys.argv[2])
