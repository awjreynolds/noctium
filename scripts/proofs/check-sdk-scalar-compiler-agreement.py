"""Check the scoped ScalarWitness compiler agreement trace and theorem closure."""

from pathlib import Path
import runpy
import sys

VERIFIER = runpy.run_path(str(Path(__file__).with_name("check-observer-export.py")))
MODEL = VERIFIER["MODEL"]
OPERATION = "TypedWitness.ScalarWitness.claim"
SCOPE = "scalar-compiler-agreement"
SOURCE = "proofs/SDKScalarCompilerAgreement.lean"
SOURCE_SHA256 = "4346ebe64c865e654a3c5ad7e647b666154d5697a59622c2b1460c07d35c1de4"
FRAME = "tests/WitnessSource.lean"
FRAME_SHA256 = "2be72fabcb65bfe915098a68649cd6fb945ddb10f43ff80d1a16fcd503b484e8"
SUPPORT = {
    "Noctium/Frontend/Core.lean":
        "1226c34cdfaa803579c33faaff066a7338b201c842c3ca897b41cb79073c2b08",
    "Noctium/Helpers.lean":
        "cb5d5fe423944f11cf54abc07dcea164d08d1f6d76fd84d5264d844a84db7511",
    "Noctium/Witness.lean":
        "82e6d8a22d055eb279f9ab7768fe7883f281f8ba16ed2b2b17467960de37bf8a",
    "Noctium/Witness/Semantics.lean":
        "e2c804a27b900661d96721f321605e7d3606a21ec2c07c41c9e6c19792fff487",
    "proofs/SDKScalarElaboration.lean":
        "eb24682da8ebc7c1c77454b731af65e39d91699e1305eefdb9c46ed43c44266d",
    "proofs/SDKScalarElaborationJoin.lean":
        "01a750602e3439f4294e7d4931cd8053734cd1b56683825dd036c098ba3eebf4",
    "proofs/SDKScalarReplay.lean":
        "bbbf680a0e64e8dd25cd6f14361c85b1546a8c1184fed42e7612e49d4086f622",
    "scripts/proofs/SDKScalarCompilerAgreement.lean":
        "e43d892a1131dce5e5bb96a37312c5b2e56ca5f33320860d488dfa1f28036ad7",
    "scripts/proofs/SDKScalarCompilerAgreementEvidence.lean":
        "26a7932b4467d3ee83bf0d5f78163f587d5095c30d8ff22893d36a70ee80f89d",
    "scripts/proofs/SDKScalarElaborationJoin.lean":
        "7f85206eba1eba0439e39b862c3782ee62e144d9f2797456b29e14e132bf56f5",
}
RETAINED = "docs/development/sdk-scalar-compiler-agreement.json"
REPORT = "7d607c6248987b73dfe401a125ee65c1ffef17f414c08984cdf99551d72ab43d"
PROOFS = "6c45ba27efa920d8ba60e655694dab33de7c400e0c949b1022e0fb49483f260f"


def check_inputs(root=None):
    root = Path(__file__).resolve().parents[2] if root is None else root
    for path, digest in {SOURCE: SOURCE_SHA256, FRAME: FRAME_SHA256, RETAINED: REPORT, **SUPPORT}.items():
        VERIFIER["check"](root / path, digest)


def replay(directory, exporter):
    check_inputs()
    VERIFIER["audit_report"](
        directory, exporter, module="proofs.SDKScalarCompilerAgreement", stem=SCOPE,
        report_pin=REPORT, model_pin=MODEL, proofs_pin=PROOFS,
    )
    check_inputs()


if __name__ == "__main__":
    if len(sys.argv) != 3:
        raise SystemExit("usage: check-sdk-scalar-compiler-agreement.py DIRECTORY LEANEXPORT")
    replay(Path(sys.argv[1]), sys.argv[2])
