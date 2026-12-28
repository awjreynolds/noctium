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
PROOFS = "944499d39fce178da809a6f540b892eaeef53821f627e7ab5db6aee47815d7d2"
INPUTS = {
    "docs/development/sdk-scalar-independent-replies.json": REPORT,
    "proofs/SDKScalarIndependentReplies.lean":
        "480b0591e3f803f2570251e08a96611825ea13fe9d39d2722528d98905806cf0",
    "scripts/proofs/SDKScalarIndependentReplies.lean":
        "fc89be7df9faf1d435ed1bc3b11006977a797506545fe70e9a26ab24669a2cfa",
    "proofs/SDKScalarFinality.lean":
        "ab51d13ee5753e5a1e5916ad60f4f259195eb3fe98a8574992e1207dfc0d647c",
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
