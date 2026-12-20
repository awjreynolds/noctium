"""Replay the five ScalarWitness source reconstruction theorems in a fresh kernel."""

from pathlib import Path
import runpy
import sys

VERIFIER = runpy.run_path(str(Path(__file__).with_name("check-observer-export.py")))
MODEL = VERIFIER["MODEL"]
SCOPE = "scalar-source-reconstruction"
OPERATION = "TypedWitness.ScalarWitness.claim"
FRAME = "tests/WitnessSource.lean"
EDITION = "docs/development/sdk-scalar-edition-call-host.json"
SOURCE = "proofs/SDKScalarSourceReconstruction.lean"
SOURCE_SHA256 = "ced00da61bbb00ea0b2cc247d0d84cb1f28af491ad18a7c1e8726e0114c7bb02"
DRIVER = "scripts/proofs/SDKScalarSourceReconstruction.lean"
RETAINED = "docs/development/sdk-scalar-source-reconstruction.json"
REPORT = "6a005564ffef9cebedb3af97d43e7394b811de2bb634b41be22ef3173369af95"
PROOFS = "c54658f8a1b71522a27719b2f0ebd8df52f3d2092f8c19917320f451272997ad"
SUPPORT = {
    DRIVER: "eb5b755772f06829d464e062b57570aa23ba92e35d48d02bc249c4fd24e8616f",
    EDITION: "b41bcb5b6e06bdc71b474ed97f87a35defc72e7d38cb4c65bd2f1ed77fdc650c",
    "Noctium/Frontend/Core.lean":
        "a5b7d614d8627cca91e032a99f0e36fa7ef8100ef77320968a6c666b9ba8faeb",
    "Noctium/IR.lean":
        "8864aa1db5ea2eb82348fe1e876a7b0de6dd9db8d38afc19c22666c213a8e98b",
    "Noctium/Semantics.lean":
        "254ef179b109cc2677f6fe6e29440a2484611bb34b2084acb278cd314ce5e07b",
    "proofs/SDKScalarSource.lean":
        "bc886516ff51cb8676d1331222b29dd230e9d63f84f48ee1311f9826e0ad4aca",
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
