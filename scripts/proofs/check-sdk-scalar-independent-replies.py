"""Replay independent lookup and cache replies against the registered claim."""

from pathlib import Path
import runpy
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
HOST = runpy.run_path(str(HERE / "check-sdk-scalar-host-inputs.py"))
REGISTRATION = runpy.run_path(str(HERE / "check-sdk-scalar-registration.py"))
VERIFIER = HOST["VERIFIER"]
REPORT = "c6baab400481cdd0c4847c4a782d4c00049e2b3198a31273d5d8b2d2b66c367b"
PROOFS = "c4b9ac1c5bfcec437b393075aba36809d330e43ef63c3194d9d7123d3eff1816"
INPUTS = {
    "docs/development/sdk-scalar-independent-replies.json": REPORT,
    "proofs/SDKScalarIndependentReplies.lean":
        "480b0591e3f803f2570251e08a96611825ea13fe9d39d2722528d98905806cf0",
    "scripts/proofs/SDKScalarIndependentReplies.lean":
        "fc89be7df9faf1d435ed1bc3b11006977a797506545fe70e9a26ab24669a2cfa",
    "proofs/SDKScalarFinality.lean":
        "08d415f8a07bff83b4cb4dea78dbf0475aad2d255b18669ed4e8f1093095b8ef",
}


def check_inputs(artifacts):
    HOST["check_inputs"](ROOT)
    REGISTRATION["check_inputs"](ROOT, artifacts)
    for path, digest in INPUTS.items():
        REGISTRATION["check_file"](ROOT / path, digest)


def replay(directory, exporter, artifacts):
    check_inputs(artifacts)
    VERIFIER["audit_report"](
        directory, exporter, module="proofs.SDKScalarIndependentReplies", stem="scalar-independent-replies",
        report_pin=REPORT, model_pin=VERIFIER["MODEL"], proofs_pin=PROOFS,
    )
    check_inputs(artifacts)


if __name__ == "__main__":
    if len(sys.argv) != 4:
        raise SystemExit("usage: check-sdk-scalar-independent-replies.py DIRECTORY LEANEXPORT ARTIFACTS")
    replay(Path(sys.argv[1]), sys.argv[2], Path(sys.argv[3]))
