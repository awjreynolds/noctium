"""Replay the five ScalarWitness source reconstruction theorems in a fresh kernel."""

from pathlib import Path
import runpy
import sys

VERIFIER = runpy.run_path(str(Path(__file__).with_name("check-observer-export.py")))
MODEL = VERIFIER["MODEL"]
SCOPE = "scalar-source-reconstruction"
OPERATION = "TypedWitness.ScalarWitness.claim"
FRAME = "tests/WitnessSource.lean"
SOURCE = "proofs/SDKScalarSourceReconstruction.lean"
SOURCE_SHA256 = "ced00da61bbb00ea0b2cc247d0d84cb1f28af491ad18a7c1e8726e0114c7bb02"
DRIVER = "scripts/proofs/SDKScalarSourceReconstruction.lean"
RETAINED = "docs/development/sdk-scalar-source-reconstruction.json"
REPORT = "6a005564ffef9cebedb3af97d43e7394b811de2bb634b41be22ef3173369af95"
PROOFS = "c54658f8a1b71522a27719b2f0ebd8df52f3d2092f8c19917320f451272997ad"
SUPPORT = {
    DRIVER: "eb5b755772f06829d464e062b57570aa23ba92e35d48d02bc249c4fd24e8616f",
    "Noctium/Frontend/Core.lean":
        "1226c34cdfaa803579c33faaff066a7338b201c842c3ca897b41cb79073c2b08",
    "Noctium/IR.lean":
        "df785738d4795ec49bf81c5c3f290c3985255c3bd1eb794c1519f067ccf23881",
    "Noctium/Semantics.lean":
        "8fd872276ad7ba652ae27de5b30a2f1f86b762a5171e24387d7e19751414ee1b",
    "proofs/SDKScalarSource.lean":
        "f27f57b657139b31b97f3fc40c59a7b392f5530dbd5bce3e4033301621a0a8a4",
    "proofs/SDKScalarPolicy.lean":
        "367e2c26dc3869be7449d068a4cba59559094ef09ba77cc9696076e2cc0abfa2",
    "proofs/SDKScalarVerification.lean":
        "e76ae46b149606c6076e8c07c2bed1bbbf65768fa08f289c7b8c0f6aec7792c9",
    "proofs/SDKScalarElaboration.lean":
        "eb24682da8ebc7c1c77454b731af65e39d91699e1305eefdb9c46ed43c44266d",
}

FRAME_SHA256 = "2be72fabcb65bfe915098a68649cd6fb945ddb10f43ff80d1a16fcd503b484e8"


def check_inputs(root):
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
