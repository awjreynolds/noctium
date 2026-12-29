"""Replay the five ScalarWitness source reconstruction theorems in a fresh kernel."""

from pathlib import Path
import runpy
import sys

VERIFIER = runpy.run_path(str(Path(__file__).with_name("check-observer-export.py")))
PARTS = runpy.run_path(str(Path(__file__).with_name("divided_inputs.py")))
MODEL = VERIFIER["MODEL"]
SCOPE = "scalar-source-reconstruction"
OPERATION = "TypedWitness.ScalarWitness.claim"
FRAME = "contracts/WitnessSource.lean"
SOURCE = "proofs/SDKScalarSourceReconstruction.lean"
SOURCE_SHA256 = "d0c6ade5042e7c5f1dd18135101ff4f0ab3cc9a00a5f3ee0fab790f8e9e0e6c0"
DRIVER = "scripts/proofs/SDKScalarSourceReconstruction.lean"
RETAINED = "docs/development/sdk-scalar-source-reconstruction.json"
REPORT = "6a005564ffef9cebedb3af97d43e7394b811de2bb634b41be22ef3173369af95"
PROOFS = "db95e022f0f9e855e6c2bae10c16305242a7dd52d90e1f840ef74e5361684bd2"
SUPPORT = {
    DRIVER: "eb5b755772f06829d464e062b57570aa23ba92e35d48d02bc249c4fd24e8616f",
    "Noctium/Frontend/Core.lean":
        "49744feb85ae23e1064434572bdc52c57d91f11d2e646df71f1e4fb779e4e36d",
    "Noctium/IR.lean":
        "95343982264689b7d14deeec9bd771cae171fef1d0441ed81f83f23b42f90a63",
    "Noctium/Semantics.lean":
        "31cf04655bbc03fdeeae60a639f7a8ce3f933a60d577fd7115c1c651f6ac30ad",
    "proofs/SDKScalarSource.lean":
        "3a3cc6b8cb6dc71f08e59ee6aab41383679d777f97a55f7aba6dd009799153c9",
    "proofs/SDKScalarPolicy.lean":
        "367e2c26dc3869be7449d068a4cba59559094ef09ba77cc9696076e2cc0abfa2",
    "proofs/SDKScalarVerification.lean":
        "e76ae46b149606c6076e8c07c2bed1bbbf65768fa08f289c7b8c0f6aec7792c9",
    "proofs/SDKScalarElaboration.lean":
        "eb24682da8ebc7c1c77454b731af65e39d91699e1305eefdb9c46ed43c44266d",
}

FRAME_SHA256 = "b4bda4b8f401ac4dacb5ee9828f96aabe6a437666047c5e7aa6a72e02b1031ad"


def check_inputs(root):
    PARTS["check_parts"](root, SUPPORT)
    for path, digest in {SOURCE: SOURCE_SHA256, FRAME: FRAME_SHA256, RETAINED: REPORT, **SUPPORT}.items():
        VERIFIER["check"](root / path, digest)


def replay(directory, exporter):
    root = Path(__file__).resolve().parents[2]
    check_inputs(root)
    VERIFIER["audit_report"](
        directory, exporter, module="proofs.SDKScalarSourceReconstruction", stem=SCOPE,
        report_pin=REPORT, model_pin=VERIFIER["MODEL"], proofs_pin=PROOFS,
    )
    check_inputs(root)


if __name__ == "__main__":
    if len(sys.argv) != 3:
        raise SystemExit("usage: check-sdk-scalar-source-reconstruction.py DIRECTORY LEANEXPORT")
    replay(Path(sys.argv[1]), sys.argv[2])
