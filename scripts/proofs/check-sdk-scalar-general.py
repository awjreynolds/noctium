"""Replay the scalar translation validator against the production witness compiler."""

from pathlib import Path
import runpy
import sys

BODY = runpy.run_path(str(Path(__file__).with_name("check-sdk-scalar-body.py")))
VERIFIER = BODY["VERIFIER"]
REPORT = "4f969086805b263dbb9b010c22fd87d1ccb4b25ce58c343249a97240191166b2"
PROOFS = "0b5273f389c7d448c742d441da2dd8be38eb62d222ca3984106532cfba7ce218"
INPUTS = {
    "proofs/SDKScalarGeneral.lean":
        "cb0853fb9217634334cef171d55f465f0cbf7128fa5e85514c96e47b6f8db97f",
    "scripts/proofs/SDKScalarGeneral.lean":
        "9ca91387a92882f7fedb0c54c70b0bf97b1ba1da8ef2d4dfdf530697dc5bc818",
    "docs/development/sdk-scalar-general.json": REPORT,
    "proofs/SDKScalarReplay.lean":
        "bbbf680a0e64e8dd25cd6f14361c85b1546a8c1184fed42e7612e49d4086f622",
    "proofs/SDKScalarRecording.lean":
        "ca6a3cceb26b12c06af315180537a2c04221d8dbedc07849fe5d8ee5d4d43dd3",
    "Noctium/Witness.lean":
        "cafec0e8da5ef94cbca7fff2a58482b8173031a5d7622f18e356b7bb6ef4b8b2",
    "Noctium/Witness/Semantics.lean":
        "c777c11ec7259fbe749276dc78d9dc10458a0605d630eba48a8bcacd97eb2b03",
    "Noctium/Helpers.lean":
        "d8fad06c38b14b41d533654b806e6ab9026582ec22fdd662e1fcba688861d033",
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
