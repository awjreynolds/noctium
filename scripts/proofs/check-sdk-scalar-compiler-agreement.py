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
        "42a991b2ab12421a1f6b0471f9dd63933ac0d588025991d15b6fe3d4534cd4d2",
    "Noctium/Frontend/Core/CallArguments.lean":
        "05de138f2034aa79df95addc2cfc6e13d440e7496b58f67f6d0de536dc8a05ef",
    "Noctium/Frontend/Core/Documentation.lean":
        "f4a8bb465ddafef5235bdce4b660c794d6da968ab7bda5f181dff478c1a0e62b",
    "Noctium/Frontend/Core/Expression/Aggregates.lean":
        "4b5d729b118d83fdf4ef0b58a49c4ed9c93bf7481523cab5f4b38e49e4dff241",
    "Noctium/Frontend/Core/Expression/Bytes.lean":
        "69fd0f6722a4eb634b87231bebda87b037f6aea947ad3d846afaa825b114d01f",
    "Noctium/Frontend/Core/Expression/BytesWire.lean":
        "f6d4bc38f9759043ac48e61223aaece9b97737a30b1b1358025b279b3ee96dcf",
    "Noctium/Frontend/Core/Expression/Control.lean":
        "3786bed7df76366c5c524ccfc4d04ebb6c941e583212e4da71d93470daf00949",
    "Noctium/Frontend/Core/Expression/ControlCommitment.lean":
        "5c31f0a13664b73b64be25da5c196bbe09b0918e73e893c23218633bee80911e",
    "Noctium/Frontend/Core/Expression/ControlScope.lean":
        "1c643f2d92b3e22168429b9f9adc6f552e9ac44bc26e25b4e653d4acbcfb23a9",
    "Noctium/Frontend/Core/Expression/Curves.lean":
        "9e307138c0c0ce39f405f39a3ead7d6c1d88398d2ace75fcd36c18cd2c450134",
    "Noctium/Frontend/Core/Expression/Hashes.lean":
        "076ec82b5720c84cf079059c200581cd71742f9ab569f5b45cb0ba3c535aa48f",
    "Noctium/Frontend/Core/Expression/Number.lean":
        "fb8aae6cfb704b0096787510deb7f63c46b268b5ef10bb2193098c1dd71bf246",
    "Noctium/Frontend/Core/Expression/NumberArithmetic.lean":
        "2b8d4fbae44f87d260a2997c8784fd0dc9fdaa88a6c6c3308d1b4852eae33b67",
    "Noctium/Frontend/Core/Expression/NumberCast.lean":
        "fc7f6d780264332a344696296a4ec5df1110c6bedfb542689dfc4a0bc86868ac",
    "Noctium/Frontend/Core/Expression/NumberChoice.lean":
        "372bdaf031e3aa7949435d2dce4f1ea80157d9b41390bee582e3cb612f122ce7",
    "Noctium/Frontend/Core/Expression/NumberJoin.lean":
        "e1a5d65e58f417c36ad284e3aa7bcbd5edf94b1181f42414dc37908c5cf8113a",
    "Noctium/Frontend/Core/Expression/Shared.lean":
        "cde71fb019104b3b69e9a629cc3094d01a0220c265bdad166e4e784b56100df3",
    "Noctium/Frontend/Core/LongList.lean":
        "46c62902175543d2f35407a0ebdbf7ab5839683732cdc35663ef489c19a97790",
    "Noctium/Frontend/Core/StatementAction.lean":
        "2ac9e2e5ab0fc6b26f037f7ce9d2d579f7769dd5da93b67b7791e2f9e052cc76",
    "Noctium/Frontend/Core/Totality.lean":
        "83b9203720fbd61ca42fd39297020d70e3b3a864ce0857a5a74b6331ee31f955",
    "Noctium/Frontend/Core/Circuits.lean":
        "ef41375c977e889b80da097e3f18d84e699bf025288a9663ddacf14876a9ffda",
    "Noctium/Frontend/Core/CoinState.lean":
        "b0fc0191d286b69338bfb0d7f41ff5c845f504561507c50941b7e5ec8e60684b",
    "Noctium/Frontend/Core/Coins.lean":
        "4fb22dd9daea58db9d888026432165486cf971f06bf790e8c8cc3430bd356421",
    "Noctium/Frontend/Core/Commands.lean":
        "427c991fea56be0d256dd61f9940f19691f3f996807c0e58a1fa7fe04b932599",
    "Noctium/Frontend/Core/Constructor.lean":
        "86b96d846836d6dffe9924f63a7f080ebad2e493ab55a64dd3e73b46a4f051cb",
    "Noctium/Frontend/Core/ConstructorInputs.lean":
        "913d887f248c041dccfb7e971223e0f59780c2e4e0f3e2eeb0055a9101059db6",
    "Noctium/Frontend/Core/Contract.lean":
        "d8229d4d50cbe96fd2ef85a3b464a5ef7eecd7bc7a6870ab8275ac2724c511f8",
    "Noctium/Frontend/Core/Effects.lean":
        "78bec3a402aa193833278a99e669d425120813cfc2547e23680bdc2714997ad8",
    "Noctium/Frontend/Core/Entry.lean":
        "602e97f6e50ded196cb265e62af0bbe2db990598ecc6af719fa749b9a827cb5c",
    "Noctium/Frontend/Core/EntryChecks.lean":
        "8f2c5bf665c08431d4d66e3198ac5c12cbb15b7fbaee024717a1caf1e5b43c84",
    "Noctium/Frontend/Core/Events.lean":
        "b1c7fd336c4ba4504f4b7b738940783d1b4886684f67fbe449260d0f7d8cd0eb",
    "Noctium/Frontend/Core/Expressions.lean":
        "1f8faebe3a0317f27731d0f11d2e9094fd743af89cb78bdb92a80d02a72fafb9",
    "Noctium/Frontend/Core/Fields.lean":
        "f7a672aabcc455549c60489c0e9e9ae72af9fa11650fc4cdf6899fccb09efe00",
    "Noctium/Frontend/Core/Grammar.lean":
        "c98fae4d10a2227cf9693caad47938e7cab0db32128f579529359e68a9612fd8",
    "Noctium/Frontend/Core/MerkleLeaves.lean":
        "5db5a5556ef5cde4acabf71f59333c76784300c24cc4c4d907629700c9471235",
    "Noctium/Frontend/Core/ModuleCommands.lean":
        "0d160d4bfc5f847015e2ad810d335cdb5338c01aa8cb71ebf248adccc395d4e2",
    "Noctium/Frontend/Core/NominalPositions.lean":
        "841ef0599fa9dfe669fd0f5e65caf23dd310c47aa60e2d0b9cc7c839b5cfdcbe",
    "Noctium/Frontend/Core/Operations.lean":
        "6e309b44fb64b256985584f8364510c0a69afc96670d81e33d13aed3f0a172a9",
    "Noctium/Frontend/Core/Paths.lean":
        "07670c62ca8d6392422931677a52279da2af2154c9fce9b69e1f9fadf51a882b",
    "Noctium/Frontend/Core/Records.lean":
        "e17534d6378cbe21ed2f462e7e63198b85a0f5e0134f635e348fcd3e37db200f",
    "Noctium/Frontend/Core/Registry.lean":
        "c0e77c21868093ac57b50fb57695e61ea50e964b4f411c7b0927ae6e22832147",
    "Noctium/Frontend/Core/Returns.lean":
        "e0015f27c50d08f1dff236a8052790f9fd8b4ba67e857b6a1c486118f63a354e",
    "Noctium/Frontend/Core/StateDeclarations.lean":
        "c2a3f3388fe68c3becdfd3922161de15e6b9322c1e04f9327a72a2ef120baa19",
    "Noctium/Frontend/Core/Statements.lean":
        "5dcfe7e1859155563065cf063fde1ab7012219df3a172087a0743469fb9b3dd8",
    "Noctium/Frontend/Core/Storage.lean":
        "88f753dd270e36c85602a107f9ed7f399aa9c6291044005b6f0a15297b1491b9",
    "Noctium/Helpers.lean":
        "8b14e48cc5734154f22dccb786b68c3b0ffa7481826b0da84785ae0e8e22439a",
    "Noctium/Helpers/AggregateLayout.lean":
        "68624dccad5c267de46edbb1e946249660c7e2d406afb7f3608836d833c2a52c",
    "Noctium/Helpers/DeclarationChecks.lean":
        "f0494b417ab72d9caf97f9e6fc0cff158b228e6c1190a6b1545f5c6fa88484ac",
    "Noctium/Helpers/LoopExpansion.lean":
        "d36eb23cc64936a2a0d2c410f007369bc4ad7ef00452243d2d5f794dd8c2012c",
    "Noctium/Helpers/LoopPatterns.lean":
        "5a29a00da9cec3f7a094dcff85d29fc7200e6afe4b5110b1b263f64ad68d9176",
    "Noctium/Helpers/LoweredValues.lean":
        "e66dc64c463792666f011ed964f9bccdcb063c794f2e841fa946e35b4d35ef2a",
    "Noctium/Helpers/LoweringState.lean":
        "7298d84be38cc28ad68f7d8bd38617bf83168f8bc5472ffeca2aa8d4e54214f3",
    "Noctium/Helpers/NameResolution.lean":
        "e236e8ab055e3afab1230162fadb1837e2956c02b39ca08c5be3de8539d72a2c",
    "Noctium/Helpers/Program.lean":
        "8e6f86a06414be311b809583b2661d692f74e300a05af627a2294aaece0b36ab",
    "Noctium/Helpers/ProgramAnalysis.lean":
        "15852c7c2c1f4bd2d51830da1475f1be3aba18c40a72e2ad64108188aea925da",
    "Noctium/Helpers/ResultTypes.lean":
        "2f5210f15ee1c3c8384e7c808d80a961caa82df4ae6cdbb272afd8e840a5373f",
    "Noctium/Helpers/ScalarOutputs.lean":
        "a19d0102bced8afc636b66871307c3e86731c0f0e6c99d8ec1dee06d910ff823",
    "Noctium/Helpers/SourceChecks.lean":
        "b0dbb39e43357cdc88377bc5416569b7ce6afc49d5e4d1ee1700103c82457f62",
    "Noctium/Helpers/SourceLimits.lean":
        "6dc13e49899e036acbcb8bc0903726ddb75cca4030c1af627a74c96eb8e9559e",
    "Noctium/Helpers/TermLowering.lean":
        "0a35b9e0abf02f3136cee1d00a555f3402c9936e4ab1c770331e636052d5250e",
    "Noctium/Helpers/TermTypes.lean":
        "a180fd971ee74fa913f7814ace342fa575788042253fd5ae7db6c17d331bbb67",
    "Noctium/Helpers/WitnessArguments.lean":
        "1939994cb9e656a651fe93a80175a6f432280061f2cf3eedee2881475eaacd88",
    "Noctium/Witness.lean":
        "97085fe0bce4e5960ec761587970ff62e33cc513086219891459fe7f57901f8d",
    "Noctium/Witness/Ledger.lean":
        "af3eee85adb149fcfe115bfbfe825e2656ae11f084d015deb9f370bc4c9087f2",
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
