"""Check the supporting ScalarWitness staged-refusal trace and its theorem closure."""

from pathlib import Path
import runpy
import sys

VERIFIER = runpy.run_path(str(Path(__file__).with_name("check-observer-export.py")))
MODEL = VERIFIER["MODEL"]
OPERATION = "TypedWitness.ScalarWitness.claim"
SCOPE = "scalar-staged-refusal"
SOURCE = "proofs/SDKScalarStagedRefusal.lean"
SOURCE_SHA256 = "6e681058cd15fc9941215860a5efbf6dd4ff763d59ee1ccbee50d49240fbbe49"
FRAME = "tests/WitnessSource.lean"
FRAME_SHA256 = "2be72fabcb65bfe915098a68649cd6fb945ddb10f43ff80d1a16fcd503b484e8"
SUPPORT = {
    "Noctium/Witness/Semantics.lean":
        "e2c804a27b900661d96721f321605e7d3606a21ec2c07c41c9e6c19792fff487",
    "proofs/SDKScalarRecording.lean":
        "67c2b0da97495f87b1c726d565e3996074582b3c40f864c89f76872ef01303cf",
    "proofs/SDKScalarReplay.lean":
        "bbbf680a0e64e8dd25cd6f14361c85b1546a8c1184fed42e7612e49d4086f622",
    "proofs/SDKScalarRefusal.lean":
        "1ff1d73daae3870ca943f30061d1bc3d223abb78df741fc7c191f8bb8b8f38f4",
    "proofs/SDKScalarElaborationJoin.lean":
        "01a750602e3439f4294e7d4931cd8053734cd1b56683825dd036c098ba3eebf4",
    "proofs/SDKScalarFinality.lean":
        "ab51d13ee5753e5a1e5916ad60f4f259195eb3fe98a8574992e1207dfc0d647c",
    "scripts/proofs/SDKScalarStagedRefusal.lean":
        "99beac38a84c88b36f0ccae448b2d4f64d13465e5e1ebe1060014295a7a0c5da",
    "scripts/proofs/SDKScalarStagedRefusalEvidence.lean":
        "e4b5c02a508f5118fa5014d7bd8940cf1b14705c8146f1f5674dd4d0bafc0cdb",
}
RETAINED = "docs/development/sdk-scalar-staged-refusal.json"
REPORT = "a9032f0335628a614822e0c8281e150bde4c21fc41abd0762bb5b5987d360beb"
PROOFS = "0e40c2f62a722f4ff113e7e45e5968200880e5d69515f0496a7b493134b41b74"


def check_inputs(root=None):
    root = Path(__file__).resolve().parents[2] if root is None else root
    for path, digest in {SOURCE: SOURCE_SHA256, FRAME: FRAME_SHA256, RETAINED: REPORT, **SUPPORT}.items():
        VERIFIER["check"](root / path, digest)


def replay(directory, exporter):
    check_inputs()
    VERIFIER["audit_report"](
        directory, exporter, module="proofs.SDKScalarStagedRefusal", stem=SCOPE,
        report_pin=REPORT, model_pin=MODEL, proofs_pin=PROOFS,
    )
    check_inputs()


if __name__ == "__main__":
    if len(sys.argv) != 3:
        raise SystemExit("usage: check-sdk-scalar-staged-refusal.py DIRECTORY LEANEXPORT")
    replay(Path(sys.argv[1]), sys.argv[2])
