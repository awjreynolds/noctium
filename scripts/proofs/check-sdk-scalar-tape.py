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
PROOFS = "01a0a05f4ea39a7fbbeaac20166c598a63cf1271bab57874f051acd956b8a299"
INPUTS = {
    "docs/development/sdk-scalar-tape.json": REPORT,
    "proofs/SDKScalarTape.lean":
        "5803bd7e4b90a38aa2aef2957c6caa61fdbe0a8d4f25ec0b126eb768bee7ce43",
    "proofs/SDKScalarAssertionRecording.lean":
        "e1510e0f56efeea5e604cd9a29b5c9f12e601a28dc94cb6eb8f6e8f34485d736",
    "scripts/proofs/SDKScalarTape.lean":
        "c6f4e14a02d6883950c34abe5d7c2bcbb5bf6d5a49e1bef5e99de0299e892c9f",
    "proofs/SDKScalarStagedRefusal.lean":
        "9cc3a2a2da525ae8c2ee96967f1d79662a065b7ba411ffc8355c201e116b7d27",
    "proofs/SDKScalarRefusal.lean":
        "2c7c9039f4119ad34a6743f7bd0b4bc0d481dc2d0b95c3c97b49821165d75088",
    "proofs/SDKScalarFinality.lean":
        "ab51d13ee5753e5a1e5916ad60f4f259195eb3fe98a8574992e1207dfc0d647c",
    "proofs/SDKScalarElaborationJoin.lean":
        "1b084815117d30692cb4c9880952f58830fb3048ff78747af955cbfbd7d26daf",
    "proofs/SDKScalarRecording.lean":
        "30d181720c632e3d2e39dc97ffa6de67022220d6855dfad43e4e71725a27eedc",
    "proofs/SDKScalarReplay.lean":
        "72c48dbd4dc9dc038ca57d095265fd40499769d286cce015ab1afadf9cdf5789",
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
