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
PROOFS = "0cc7ddfc87c723d1997d2d9dcfc60565e7f08c1b50fb08da38fa54c62f6de774"
INPUTS = {
    "docs/development/sdk-scalar-tape.json": REPORT,
    "proofs/SDKScalarTape.lean":
        "5803bd7e4b90a38aa2aef2957c6caa61fdbe0a8d4f25ec0b126eb768bee7ce43",
    "proofs/SDKScalarAssertionRecording.lean":
        "2ff4ac32f297b8026282f1563e7a84a5fcde32eb6ff1386613eef49e98b930e3",
    "scripts/proofs/SDKScalarTape.lean":
        "c6f4e14a02d6883950c34abe5d7c2bcbb5bf6d5a49e1bef5e99de0299e892c9f",
    "proofs/SDKScalarStagedRefusal.lean":
        "6e681058cd15fc9941215860a5efbf6dd4ff763d59ee1ccbee50d49240fbbe49",
    "proofs/SDKScalarRefusal.lean":
        "1ff1d73daae3870ca943f30061d1bc3d223abb78df741fc7c191f8bb8b8f38f4",
    "proofs/SDKScalarFinality.lean":
        "ab51d13ee5753e5a1e5916ad60f4f259195eb3fe98a8574992e1207dfc0d647c",
    "proofs/SDKScalarElaborationJoin.lean":
        "01a750602e3439f4294e7d4931cd8053734cd1b56683825dd036c098ba3eebf4",
    "proofs/SDKScalarRecording.lean":
        "67c2b0da97495f87b1c726d565e3996074582b3c40f864c89f76872ef01303cf",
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
