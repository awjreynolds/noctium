"""Replay the scalar translation validator against the production witness compiler."""

from pathlib import Path
import runpy
import sys

BODY = runpy.run_path(str(Path(__file__).with_name("check-sdk-scalar-body.py")))
VERIFIER = BODY["VERIFIER"]
REPORT = "4f969086805b263dbb9b010c22fd87d1ccb4b25ce58c343249a97240191166b2"
PROOFS = "e51daff2f059e6d787d9688158ba218870cf17da5862c333c17c03d7f7bf70d5"
INPUTS = {
    "proofs/SDKScalarGeneral.lean":
        "f892888df0a4328750606194c55872f880c0dd9439fa108dd2a7e4b75d8542dd",
    "scripts/proofs/SDKScalarGeneral.lean":
        "9ca91387a92882f7fedb0c54c70b0bf97b1ba1da8ef2d4dfdf530697dc5bc818",
    "docs/development/sdk-scalar-general.json": REPORT,
    "proofs/SDKScalarReplay.lean":
        "bbbf680a0e64e8dd25cd6f14361c85b1546a8c1184fed42e7612e49d4086f622",
    "proofs/SDKScalarRecording.lean":
        "ca6a3cceb26b12c06af315180537a2c04221d8dbedc07849fe5d8ee5d4d43dd3",
    "Noctium/Witness.lean":
        "82e6d8a22d055eb279f9ab7768fe7883f281f8ba16ed2b2b17467960de37bf8a",
    "Noctium/Witness/Semantics.lean":
        "e2c804a27b900661d96721f321605e7d3606a21ec2c07c41c9e6c19792fff487",
    "Noctium/Helpers.lean":
        "cb5d5fe423944f11cf54abc07dcea164d08d1f6d76fd84d5264d844a84db7511",
}


def check_inputs(root):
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
