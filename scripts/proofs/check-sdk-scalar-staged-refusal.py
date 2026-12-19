"""Check the supporting ScalarWitness staged-refusal trace and its theorem closure."""

from pathlib import Path
import runpy
import sys

VERIFIER = runpy.run_path(str(Path(__file__).with_name("check-observer-export.py")))
MODEL = VERIFIER["MODEL"]
OPERATION = "TypedWitness.ScalarWitness.claim"
SCOPE = "scalar-staged-refusal"
SOURCE = "proofs/SDKScalarStagedRefusal.lean"
SOURCE_SHA256 = "d24e74d1c9f9ab9b59e1ec186b12656c7514bb95fb047294dca6a55a718df063"
FRAME = "tests/WitnessSource.lean"
FRAME_SHA256 = "2be72fabcb65bfe915098a68649cd6fb945ddb10f43ff80d1a16fcd503b484e8"
EDITION = "docs/development/sdk-scalar-edition-cell-reply.json"
SUPPORT = {
    EDITION: "9ac3e2e35a436def46fefa79f0509f029218f4bce5b72db057a65367d7c4e9ed",
    "Noctium/Witness/Semantics.lean":
        "c777c11ec7259fbe749276dc78d9dc10458a0605d630eba48a8bcacd97eb2b03",
    "proofs/SDKScalarRecording.lean":
        "ca6a3cceb26b12c06af315180537a2c04221d8dbedc07849fe5d8ee5d4d43dd3",
    "proofs/SDKScalarReplay.lean":
        "bbbf680a0e64e8dd25cd6f14361c85b1546a8c1184fed42e7612e49d4086f622",
    "proofs/SDKScalarRefusal.lean":
        "66dc6df70e33fb7d2e0a09de499471ff48f0cc091205b514e3aeeb67ef4cf594",
    "proofs/SDKScalarElaborationJoin.lean":
        "01a750602e3439f4294e7d4931cd8053734cd1b56683825dd036c098ba3eebf4",
    "proofs/SDKScalarFinality.lean":
        "08d415f8a07bff83b4cb4dea78dbf0475aad2d255b18669ed4e8f1093095b8ef",
    "scripts/proofs/SDKScalarStagedRefusal.lean":
        "99beac38a84c88b36f0ccae448b2d4f64d13465e5e1ebe1060014295a7a0c5da",
    "scripts/proofs/SDKScalarStagedRefusalEvidence.lean":
        "e4b5c02a508f5118fa5014d7bd8940cf1b14705c8146f1f5674dd4d0bafc0cdb",
}
RETAINED = "docs/development/sdk-scalar-staged-refusal.json"
REPORT = "a9032f0335628a614822e0c8281e150bde4c21fc41abd0762bb5b5987d360beb"
PROOFS = "6d7c70ac6ae442f185ca98ae7499c52471be690b11ab09d5d6f782ed70b51870"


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
