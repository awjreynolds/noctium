"""Replay the scalar translation validator against the production witness compiler."""

from pathlib import Path
import runpy
import sys

BODY = runpy.run_path(str(Path(__file__).with_name("check-sdk-scalar-body.py")))
VERIFIER = BODY["VERIFIER"]
PARTS = runpy.run_path(str(Path(__file__).with_name("divided_inputs.py")))
REPORT = "4f969086805b263dbb9b010c22fd87d1ccb4b25ce58c343249a97240191166b2"
PROOFS = "e7181f961854f05759a683cd078ec125e46e62c3ca49576edba8283c0319a7e7"
INPUTS = {
    "proofs/SDKScalarGeneral.lean":
        "f168ccf473fb0dbba2c4bee90a3811f8a11d051b54b696b096c96544301d1943",
    "scripts/proofs/SDKScalarGeneral.lean":
        "9ca91387a92882f7fedb0c54c70b0bf97b1ba1da8ef2d4dfdf530697dc5bc818",
    "docs/development/sdk-scalar-general.json": REPORT,
    "proofs/SDKScalarReplay.lean":
        "72c48dbd4dc9dc038ca57d095265fd40499769d286cce015ab1afadf9cdf5789",
    "proofs/SDKScalarRecording.lean":
        "30d181720c632e3d2e39dc97ffa6de67022220d6855dfad43e4e71725a27eedc",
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
}


def check_inputs(root):
    PARTS["check_parts"](root, INPUTS)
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
