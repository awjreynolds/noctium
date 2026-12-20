"""Compare the production witness tape with the SDK callback frame."""

from pathlib import Path
import runpy
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
HOST = runpy.run_path(str(HERE / "check-sdk-scalar-host-inputs.py"))
REGISTRATION = runpy.run_path(str(HERE / "check-sdk-scalar-registration.py"))
VERIFIER = HOST["VERIFIER"]
REPORT = "1cd921bff690b5211cf11c53bc3b49407d4efd786b5d70bbb50fb7956c64628d"
PROOFS = "5f3967416786363fa6cf8fbffa914d9dba82b4e7681c0c60638e0a4a2dccde83"
INPUTS = {
    "docs/development/sdk-scalar-tape.json": REPORT,
    "proofs/SDKScalarTape.lean":
        "5803bd7e4b90a38aa2aef2957c6caa61fdbe0a8d4f25ec0b126eb768bee7ce43",
    "proofs/SDKScalarAssertionRecording.lean":
        "2ff4ac32f297b8026282f1563e7a84a5fcde32eb6ff1386613eef49e98b930e3",
    "scripts/proofs/SDKScalarTape.lean":
        "c6f4e14a02d6883950c34abe5d7c2bcbb5bf6d5a49e1bef5e99de0299e892c9f",
    "proofs/SDKScalarStagedRefusal.lean":
        "d24e74d1c9f9ab9b59e1ec186b12656c7514bb95fb047294dca6a55a718df063",
    "proofs/SDKScalarRefusal.lean":
        "66dc6df70e33fb7d2e0a09de499471ff48f0cc091205b514e3aeeb67ef4cf594",
    "proofs/SDKScalarFinality.lean":
        "08d415f8a07bff83b4cb4dea78dbf0475aad2d255b18669ed4e8f1093095b8ef",
    "proofs/SDKScalarElaborationJoin.lean":
        "01a750602e3439f4294e7d4931cd8053734cd1b56683825dd036c098ba3eebf4",
    "proofs/SDKScalarRecording.lean":
        "ca6a3cceb26b12c06af315180537a2c04221d8dbedc07849fe5d8ee5d4d43dd3",
    "proofs/SDKScalarReplay.lean":
        "bbbf680a0e64e8dd25cd6f14361c85b1546a8c1184fed42e7612e49d4086f622",
}


def check_inputs(artifacts):
    HOST["check_inputs"](ROOT)
    REGISTRATION["check_inputs"](ROOT, artifacts)
    for path, digest in INPUTS.items():
        REGISTRATION["check_file"](ROOT / path, digest)


def replay(directory, exporter, artifacts):
    check_inputs(artifacts)
    VERIFIER["audit_report"](
        directory, exporter, module="proofs.SDKScalarTape", stem="scalar-tape",
        report_pin=REPORT, model_pin=VERIFIER["MODEL"], proofs_pin=PROOFS,
    )
    check_inputs(artifacts)


if __name__ == "__main__":
    if len(sys.argv) != 4:
        raise SystemExit("usage: check-sdk-scalar-tape.py DIRECTORY LEANEXPORT ARTIFACTS")
    replay(Path(sys.argv[1]), sys.argv[2], Path(sys.argv[3]))
