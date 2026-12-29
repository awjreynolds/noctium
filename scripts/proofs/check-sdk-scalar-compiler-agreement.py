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
    "Noctium/Frontend/Core/Circuits.lean":
        "8bbc0ab1b058919db04b3775101fcbe31828f7c0e4aad76ce4a7f582eacd7d8d",
    "Noctium/Frontend/Core/CoinState.lean":
        "c4aa1e521ea1a9dbd8e2bce0c84c4b7bb3f7459c79c1f53ce90efb582eddc917",
    "Noctium/Frontend/Core/Coins.lean":
        "a5ff4739dacde933dfc50e097392a80473765e789e3d048f0a47d1295da0166a",
    "Noctium/Frontend/Core/Commands.lean":
        "81823e25b0c49e61459e2f3f51ba07e4f1cecd2c4ce40e5eeb14794274e7bc78",
    "Noctium/Frontend/Core/Constructor.lean":
        "de14655f1fcb1f369d2dadcb411c7299c5191630d963176ea6dc506f9a74c6ca",
    "Noctium/Frontend/Core/ConstructorInputs.lean":
        "bb5b4c84c9e40d675344ac9989a426de969e348543f814ae887e831061bb25ff",
    "Noctium/Frontend/Core/Contract.lean":
        "fa65f2bd4656e301d5f18ab6f40786b040998329814be6bd1e2f18ca857249f2",
    "Noctium/Frontend/Core/Effects.lean":
        "ddb5dacdb57d69f00d199dad935ac093f8808082d60e12090c76d4e84a956566",
    "Noctium/Frontend/Core/Entry.lean":
        "f7b510c2080766fd3dedd4c093b2079dcbdcb50938735c128c6d58821d3cc244",
    "Noctium/Frontend/Core/EntryChecks.lean":
        "497ef83e75b879d9a33c340948879467006ff5117754be9910d8092a81846431",
    "Noctium/Frontend/Core/Events.lean":
        "9419acc561ea865d00400e53761de6366e4fa7383a2444c880aa0ca0e9ecb4a6",
    "Noctium/Frontend/Core/Expressions.lean":
        "4266f41f0a55fb253e014343c25ce5a1416a660e2a39b7e555ef9b2be391211d",
    "Noctium/Frontend/Core/Fields.lean":
        "f7a672aabcc455549c60489c0e9e9ae72af9fa11650fc4cdf6899fccb09efe00",
    "Noctium/Frontend/Core/Grammar.lean":
        "1607939eef9a55febf54943dd1588d6ee05450543d1c8dd30e9146ec58ce1937",
    "Noctium/Frontend/Core/MerkleLeaves.lean":
        "5db5a5556ef5cde4acabf71f59333c76784300c24cc4c4d907629700c9471235",
    "Noctium/Frontend/Core/ModuleCommands.lean":
        "0d160d4bfc5f847015e2ad810d335cdb5338c01aa8cb71ebf248adccc395d4e2",
    "Noctium/Frontend/Core/NominalPositions.lean":
        "841ef0599fa9dfe669fd0f5e65caf23dd310c47aa60e2d0b9cc7c839b5cfdcbe",
    "Noctium/Frontend/Core/Operations.lean":
        "0da091ef4c965ecc865cd1b6ccdd4318741c8705fdb8df74afd4184da9dc2f0f",
    "Noctium/Frontend/Core/Paths.lean":
        "07670c62ca8d6392422931677a52279da2af2154c9fce9b69e1f9fadf51a882b",
    "Noctium/Frontend/Core/Records.lean":
        "dbcc5be5bbc8028142a9dc7f49ba95fa7c9da2879e85e2893c47432a5d097aa3",
    "Noctium/Frontend/Core/Registry.lean":
        "b0b55c1801694fd6ac8328030792fd73109011adc7686898e917b3cf3621d271",
    "Noctium/Frontend/Core/Returns.lean":
        "e0015f27c50d08f1dff236a8052790f9fd8b4ba67e857b6a1c486118f63a354e",
    "Noctium/Frontend/Core/StateDeclarations.lean":
        "8024df6b3a6e53aa124620fb3f16b04f90633a69aef184b253fbceb8c8c07930",
    "Noctium/Frontend/Core/Statements.lean":
        "c89532865ab41b12e6141c4e923d41ceb82ef8d2e17fc272caafcf4381b85566",
    "Noctium/Frontend/Core/Storage.lean":
        "88f753dd270e36c85602a107f9ed7f399aa9c6291044005b6f0a15297b1491b9",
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
