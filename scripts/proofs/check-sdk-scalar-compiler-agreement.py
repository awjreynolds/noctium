"""Check the scoped ScalarWitness compiler agreement trace and theorem closure."""

from pathlib import Path
import runpy
import sys

VERIFIER = runpy.run_path(str(Path(__file__).with_name("check-observer-export.py")))
PARTS = runpy.run_path(str(Path(__file__).with_name("divided_inputs.py")))
MODEL = VERIFIER["MODEL"]
OPERATION = "TypedWitness.ScalarWitness.claim"
SCOPE = "scalar-compiler-agreement"
SOURCE = "proofs/SDKScalarCompilerAgreement.lean"
SOURCE_SHA256 = "4346ebe64c865e654a3c5ad7e647b666154d5697a59622c2b1460c07d35c1de4"
FRAME = "contracts/WitnessSource.lean"
FRAME_SHA256 = "b4bda4b8f401ac4dacb5ee9828f96aabe6a437666047c5e7aa6a72e02b1031ad"
SUPPORT = {
    "Noctium/Frontend/Core.lean":
        "49744feb85ae23e1064434572bdc52c57d91f11d2e646df71f1e4fb779e4e36d",
    "Noctium/Helpers.lean":
        "58d7c97a5433a2d923606ac109b08843316f1bac8ee2397f0f256e5c5531e44f",
    "Noctium/Witness.lean":
        "980e882976f9fc64127a750ec446a6ced1fe9373323bbe642a27d3eda9071188",
    "Noctium/Witness/Semantics.lean":
        "af3fbbe42d8db5a849f208190f0ca663fc5f4d3df8931bfcdc735ac7c17dec47",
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
        "7f7ddd0c0c5c59c042741d9993c82bb6957afa93372040b2b5784777816d2df2",
}
RETAINED = "docs/development/sdk-scalar-compiler-agreement.json"
REPORT = "7d607c6248987b73dfe401a125ee65c1ffef17f414c08984cdf99551d72ab43d"
PROOFS = "31a4a591915687c5399b58095f640240a650616468c6023ac8f4b987603ada7f"


def check_inputs(root=None):
    root = Path(__file__).resolve().parents[2] if root is None else root
    PARTS["check_parts"](root, SUPPORT)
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
