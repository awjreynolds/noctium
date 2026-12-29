"""Check the supporting ScalarWitness staged-refusal trace and its theorem closure."""

from pathlib import Path
import runpy
import sys

VERIFIER = runpy.run_path(str(Path(__file__).with_name("check-observer-export.py")))
PARTS = runpy.run_path(str(Path(__file__).with_name("divided_inputs.py")))
MODEL = VERIFIER["MODEL"]
OPERATION = "TypedWitness.ScalarWitness.claim"
SCOPE = "scalar-staged-refusal"
SOURCE = "proofs/SDKScalarStagedRefusal.lean"
SOURCE_SHA256 = "6e681058cd15fc9941215860a5efbf6dd4ff763d59ee1ccbee50d49240fbbe49"
FRAME = "contracts/WitnessSource.lean"
FRAME_SHA256 = "b4bda4b8f401ac4dacb5ee9828f96aabe6a437666047c5e7aa6a72e02b1031ad"
SUPPORT = {
    "Noctium/Witness/Semantics.lean":
        "af3fbbe42d8db5a849f208190f0ca663fc5f4d3df8931bfcdc735ac7c17dec47",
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
        "b95bb8fbb267f5aa1b346b5d0736375abd05aaecc84372185777e46793d01c88",
    "scripts/proofs/SDKScalarStagedRefusalEvidence.lean":
        "e4b5c02a508f5118fa5014d7bd8940cf1b14705c8146f1f5674dd4d0bafc0cdb",
}
RETAINED = "docs/development/sdk-scalar-staged-refusal.json"
REPORT = "a9032f0335628a614822e0c8281e150bde4c21fc41abd0762bb5b5987d360beb"
PROOFS = "c5dad6944d29aeb8546ddecea7d77b73464ccf1569538c19da771007fa695bf3"


def check_inputs(root=None):
    root = Path(__file__).resolve().parents[2] if root is None else root
    PARTS["check_parts"](root, SUPPORT)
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
