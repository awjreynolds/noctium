"""Replay the scalar translation validator against the production witness compiler."""

from pathlib import Path
import runpy
import sys

BODY = runpy.run_path(str(Path(__file__).with_name("check-sdk-scalar-body.py")))
VERIFIER = BODY["VERIFIER"]
PARTS = runpy.run_path(str(Path(__file__).with_name("divided_inputs.py")))
REPORT = "4f969086805b263dbb9b010c22fd87d1ccb4b25ce58c343249a97240191166b2"
PROOFS = "e7181f961854f05759a683cd078ec125e46e62c3ca49576edba8283c0319a7e7"
INPUTS = {
    "proofs/SDKScalarGeneral.lean":
        "8b1e2bbba6d16f7ad29fc92216b194dd91a3d46539d2ebe448a2e5cbdaacfe14",
    "scripts/proofs/SDKScalarGeneral.lean":
        "9ca91387a92882f7fedb0c54c70b0bf97b1ba1da8ef2d4dfdf530697dc5bc818",
    "docs/development/sdk-scalar-general.json": REPORT,
    "proofs/SDKScalarReplay.lean":
        "bbbf680a0e64e8dd25cd6f14361c85b1546a8c1184fed42e7612e49d4086f622",
    "proofs/SDKScalarRecording.lean":
        "67c2b0da97495f87b1c726d565e3996074582b3c40f864c89f76872ef01303cf",
    "Noctium/Witness.lean":
        "980e882976f9fc64127a750ec446a6ced1fe9373323bbe642a27d3eda9071188",
    "Noctium/Witness/Semantics.lean":
        "af3fbbe42d8db5a849f208190f0ca663fc5f4d3df8931bfcdc735ac7c17dec47",
    "Noctium/Helpers.lean":
        "58d7c97a5433a2d923606ac109b08843316f1bac8ee2397f0f256e5c5531e44f",
}


def check_inputs(root):
    PARTS["check_parts"](root, INPUTS)
    BODY["check_inputs"](root)
    for path, digest in INPUTS.items():
        VERIFIER["check"](root / path, digest)


def replay(directory, exporter):
    root = Path(__file__).resolve().parents[2]
    check_inputs(root)
    VERIFIER["audit_report"](
        directory, exporter, module="proofs.SDKScalarGeneral", stem="scalar-general",
        report_pin=REPORT, model_pin=VERIFIER["MODEL"], proofs_pin=PROOFS,
    )
    check_inputs(root)


if __name__ == "__main__":
    if len(sys.argv) != 3:
        raise SystemExit("usage: check-sdk-scalar-general.py DIRECTORY LEANEXPORT")
    replay(Path(sys.argv[1]), sys.argv[2])
