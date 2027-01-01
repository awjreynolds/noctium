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
FRAME_SHA256 = "dee7474ddda1ed747fcade43f0182bdbbaa3b28945984c487b6dd8560b1ce420"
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
        "244072955f6c933e670d8d215078beae91d33eabbaf49146a2bc227466f41b14",
    "Noctium/Witness/RecordReplay.lean":
        "56bd7e240631f664cda757fc6b28a16be979f3e29acc967d6edc36c91b791cc8",
    "Noctium/Witness/Semantics/BoundaryExamples.lean":
        "e676699dbd16a793438ed48a7ea40ad6774a6813484a3ed56d24b5105a62cd5b",
    "Noctium/Witness/Semantics/ErasedProgram.lean":
        "7bfd0773aa96d45536c35edf97e900bd51d18ce558a7e6ede9e3105442999d46",
    "Noctium/Witness/Semantics/Evaluator.lean":
        "1a9394978b913606d2262ccc5cda79ad66beec372f69a74ec805c0d1ea20f547",
    "Noctium/Witness/Semantics/FailedReplay/Body.lean":
        "49d196681eebef771523db6dc697a70b7c785037a426d55df0a9095d57dc1421",
    "Noctium/Witness/Semantics/FailedReplay/Evaluator.lean":
        "8a0aa868d6a7f34f7cc5efba047ef3cb20051185ec8769768b97edab6672900d",
    "Noctium/Witness/Semantics/FailedReplay/HelperCall.lean":
        "28ccfe7df1dcc5ff3cfaa43eeaba4ae1fb14fcffa41aea9f31fe13e7eb84faed",
    "Noctium/Witness/Semantics/FailedReplay/Relation.lean":
        "342b02af0a1bd6cbfc46f50debcf44291d899e4685f05dfda9d03593609027d5",
    "Noctium/Witness/Semantics/FailedReplay/Term.lean":
        "00b769bd256b8d553c0a7f6ea632edbfa9eb13e3ce3ca331e54eca6d8e4339f9",
    "Noctium/Witness/Semantics/FailedReplay/WitnessCall.lean":
        "c2ea543c19332dd7e58be5d0825ff1f8b27757a66e705a90b7af01cdc6368cd6",
    "Noctium/Witness/Semantics/HostBoundary.lean":
        "303924fed2e40c4e3cc4bc3831efac621c9cd184bf5fa2834657261d7758a0cd",
    "Noctium/Witness/Semantics/Machine.lean":
        "52a627b9595aaadb9c867808ff7e8052d8700e19728a23f94a5c15a65aeea55a",
    "Noctium/Witness/Semantics/NativeAdmission.lean":
        "9a9d416995ac09e04469fea47f85ac89a49ebcc49f9db0694ed69dd150a9ad0a",
    "Noctium/Witness/Semantics/OperationResults.lean":
        "d95f1a70c55a36b7d636e7bfab18cdafb6d9309d723cc100a47a0251cad856d7",
    "Noctium/Witness/Semantics/RecordingRules.lean":
        "10eed9ad475e5c9189d40dfa484ad517df36c37c5e7a232fe3690bfb09126874",
    "Noctium/Witness/Semantics/RecordingSafety.lean":
        "6a15e60af3ba325c5b72e2c22782b88a285c84b1ac8327db63a56a5b7c50f700",
    "Noctium/Witness/Semantics/ReplayInputs.lean":
        "44b8a84201973ca63630b9a63521071bf83bb4cc1780d9ce40cfb6df75c2bdde",
    "Noctium/Witness/Semantics/RuntimeValues.lean":
        "e26d5f6591a4c283d646e0c215fd20bcd259f2946ffb06caf2a83f57cd5456f4",
    "Noctium/Witness/Semantics/SuccessfulReplay/Body.lean":
        "ba3c14252cd427e12053828f79875dabe593dabc5044d27a13b54d279be11c04",
    "Noctium/Witness/Semantics/SuccessfulReplay/Evaluator.lean":
        "eba08b26e5d764038349df330d9691fa49ef50a2dd4d3728c9f930e36befd42d",
    "Noctium/Witness/Semantics/SuccessfulReplay/HelperCall.lean":
        "5baca34274c964db497549189f72b7949252941e589837441e6a451ad734a9f6",
    "Noctium/Witness/Semantics/SuccessfulReplay/Relation.lean":
        "34111d71826dbab974237a99f887b08760cc71dc802b0f5af2f0affc7f1e409a",
    "Noctium/Witness/Semantics/SuccessfulReplay/Term.lean":
        "fbfe4350842edc3c6665d3702480019d6330589be6cc8ff490080a28a09a2838",
    "Noctium/Witness/Semantics/SuccessfulReplay/WitnessCall.lean":
        "f056adb745b4ca788b49963ddedb5983a4d24b97d706215852a7793bd7d9210e",
    "Noctium/Witness/StageErasure.lean":
        "37538f81f8bf16d208ce903d27d7f51c481b15d3301bc944fa1a56f654456f14",
    "proofs/SDKScalarElaboration.lean":
        "f4b1ddb0b204986da64272f0838c5ebfec43be948d1fc6a56075f2f90c3529d0",
    "proofs/SDKScalarElaborationJoin.lean":
        "1b084815117d30692cb4c9880952f58830fb3048ff78747af955cbfbd7d26daf",
    "proofs/SDKScalarReplay.lean":
        "72c48dbd4dc9dc038ca57d095265fd40499769d286cce015ab1afadf9cdf5789",
    "scripts/proofs/SDKScalarCompilerAgreement.lean":
        "e43d892a1131dce5e5bb96a37312c5b2e56ca5f33320860d488dfa1f28036ad7",
    "scripts/proofs/SDKScalarCompilerAgreementEvidence.lean":
        "26a7932b4467d3ee83bf0d5f78163f587d5095c30d8ff22893d36a70ee80f89d",
    "scripts/proofs/SDKScalarElaborationJoin.lean":
        "2b25fa917520234e622a58cd65085a91695d9f74a595f167ca236fc2e4f52c84",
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
