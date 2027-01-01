"""Replay the pair provider schedule and invocation journal."""
from pathlib import Path
import runpy
import sys

VERIFIER = runpy.run_path(str(Path(__file__).with_name("check-observer-export.py")))
PARTS = runpy.run_path(str(Path(__file__).with_name("divided_inputs.py")))
MODEL = VERIFIER["MODEL"]
SOURCE = "proofs/SDKPairProvider.lean"
SOURCE_SHA256 = "66530eaa05489cd75e338385d5ecef46046ef19445c786ae03771e3997380982"
FRAME = "proofs/SDKPairABI.lean"
FRAME_SHA256 = "6712cc329ff3fd3ad36285d8b59f4f39739e5eca78489877e6ae6117231f2276"
SUPPORT = {
    "proofs/SDKPairPending.lean":
        "36b620b83103bb54b9b10f768a18508576cb9eb6fec59be6bdfac665f5fb971d",
    "scripts/proofs/SDKPairPending.lean":
        "97f00d91c1f473127da2e6917518865f2d7662d7b9a0499721295b9a7fcac069",
    "runtime/src/control.rs":
        "6b6d7ff686ff552d9f3f3ccc979bdce1f32d8cdb17c22b5db33eabf9445b3540",
    "runtime/src/control/assertion.rs":
        "e967b773e72079148a878f40a5815abf29827aaa52e8865c39d32a21434e6c2b",
    "runtime/src/control/budget.rs":
        "7d033377da31fe9486ab26426394d24a3aa8c1b79bc97e95d62f3ca6ca853c60",
    "runtime/src/control/descriptor.rs":
        "3a19ad14a3119733073766c9ddf8269a06e1d845e65ad7cefc7329518c545487",
    "runtime/src/control/limits.rs":
        "ca57617fd9776094e116d6a35b7d2695bbbbe17089f4fc09293d61c4f43cd8b6",
    "runtime/src/control/native/binding.rs":
        "44e8cac9808beecbc09474175e56183d9dd85d00da59eaa2f8365820fa1904da",
    "runtime/src/control/native/guard.rs":
        "d1059b952becc1edbf3a1f3f214e1b7746f68c7fd35e4fb8f2af61ae1af25c03",
    "runtime/src/control/native/impact_inputs.rs":
        "c26f53bb20f5579e4cfdcc01260b696f796083884b27f561b0e39620b92cd9d4",
    "runtime/src/control/native/ledger_boundaries.rs":
        "6d3b08a9aa9872867c68991b45e94fdcf3131797a841c18a89c47ca13c291a63",
    "runtime/src/control/native/ledger_calls.rs":
        "239058a0be733eecc2ea08e2749f97f5ed870d9bf99966cd34f11708a73d41ed",
    "runtime/src/control/native/relation.rs":
        "ff005518b864cf7c6c713a449f930d11f9de19ad7215e6e90316b76f69f816de",
    "runtime/src/control/native/tests.rs":
        "324b1d523012c9fbbc884edb4a85bb965af3521acf9faec4bb6096f1f3e1c397",
    "runtime/src/control/native.rs":
        "b8c1ae2843a013882e3e5687ff4ed8711addec8017cb5411297ac795737393f5",
    "runtime/src/control/operation_tests/bytes.rs":
        "ce142765d54b350b79dfefcb4ded5eb43b8366339fb8e5b836666848e25f9149",
    "runtime/src/control/operation_tests/curves.rs":
        "ddcd4652c2767f049b56543249600411a6848b93b78bf5c2640056648cc87abe",
    "runtime/src/control/operation_tests/scalars.rs":
        "1aba919697523faab47d8181e4f6f6d53cd04c61d7029b01278d82848ff2a501",
    "runtime/src/control/operation_tests.rs":
        "af6b3b843060683224fd28b2f1beea35868b1904ba1d2551f8b32e21634a149f",
    "runtime/src/control/operations/bytes.rs":
        "d11952150136211e38b125464a34e62a7cf6aaf4f1a7dc48f6bb2dd4262e3aae",
    "runtime/src/control/operations/curves.rs":
        "36c92b57333c804da763e8361de927bc1f63fbb1e0eda23d336592a0d643fc3d",
    "runtime/src/control/operations/fab.rs":
        "68609eb7c755ae0109c70c168194a94bc9c9e16341f5615ed104af8c83e97455",
    "runtime/src/control/operations.rs":
        "213f968621e4f9f4c6e8c3fc94ccc0d4106ea07cb1dbae54231fab27747e8eb1",
    "runtime/src/control/plan/expressions.rs":
        "6591f32982568e397b5c40ec4f674403a328e932d40923bd6b3a97b8f210f1c2",
    "runtime/src/control/plan/loop_depth.rs":
        "69d07295322ffda6194cf25063db2703a04e41df24c56fac5be9c1146809af59",
    "runtime/src/control/plan/statements.rs":
        "4ab85a765ecad058448c097a03ee059e7642127d280f8a613fd0fc3160e9fe17",
    "runtime/src/control/plan.rs":
        "b2b2bf3762c95b107769abc929232e6722afaccef1c5c5375d1cee663eedada2",
    "runtime/src/control/response.rs":
        "dc072338c9f20a0ff3206a2b8305fa8075f5dfa3af350e837b53e48441d84847",
    "runtime/src/control/session/advance.rs":
        "575cf8cde48a077459b1230bf09add47776f8881b02006c0ea3ade9447a872aa",
    "runtime/src/control/session/completed_invocation_tests/guarded_journal.rs":
        "df763e31ee47e72c7ee96b7bba75dc13ca4df99a4bc6eb7bf7eb3d187dee3caf",
    "runtime/src/control/session/completed_invocation_tests.rs":
        "d69fbd41aaab2844ffc413f13265c9bea91c9898272404e867770a41c84bc0b1",
    "runtime/src/control/session/completion.rs":
        "e28f3e49ff88cd1f871e34e7f394c620318e262e79f11e9b499a518d467bc786",
    "runtime/src/control/session/constant_flow.rs":
        "cc991fa864e817c34caadd70035ce6077f323d5a90fcd8ec11434974ad160bf2",
    "runtime/src/control/session/exchange.rs":
        "b40d36ae21ac8d0a2833015d951737d83e58659e84cb68bc0e89c20193d408b7",
    "runtime/src/control/session/native_inputs.rs":
        "5cfd4836a8aaef142cba95d5ed570245a8519c6c885139c8b1dc92e2bd2a6805",
    "runtime/src/control/session/replay.rs":
        "fa771097ea39fab26d54425e1620a3eebd7a4cf8a881a4f628b7b10149a0b501",
    "runtime/src/control/session/start.rs":
        "2a7c0a84c4447f05d5788431a4fd6d0f9c709610e36f585c42d4c91c0d266ecc",
    "runtime/src/control/session/step.rs":
        "cb82c2eb09c2340f3f8270ed1a41ec881706300591d5e157c92c69a5dc002f89",
    "runtime/src/control/session/task.rs":
        "8e46b0df34a657f436b0d72baa1493db5460ad2eb548c907cfcfe5120625e2e5",
    "runtime/src/control/session/tracked.rs":
        "5e1a8c1ab8a57ebc247a5b7acc53345c043207e7866c9b994513f624cdfffb48",
    "runtime/src/control/session.rs":
        "52c02a7e2232293f6bf9ca9336478f6a0389fc921572c579048a4ce2569c0a0c",
    "runtime/src/control/syntax.rs":
        "67b2fa77cdfe960bf5236ea1088a77286abd2deecd04c8708b4c91fd993d44c8",
    "runtime/src/control/target.rs":
        "592c0c981e7952fd94e137a91d9a735a52a359fc24ab0400f0b6d997cf0f440e",
    "runtime/src/control/test_support.rs":
        "c1214ae60bef971636a66ba0866bd7d9da6e65865646ea089e8663020c59d6b1",
    "runtime/src/control/types.rs":
        "5e60a38748e7a32ac442d030b6dca379fb481b2d7aeba228546381a48fe7c80e",
    "runtime/src/control/value_wire.rs":
        "23acf007ccb9308e0503dbd477c0dd4266c2f6d6f6e41c131ba0def69d3b5cdb",
    "runtime/src/control/witness_artifacts.rs":
        "8db7527c94aa9a3510eebfb33c17e24fc8e842d5d2de867cf557c3aede26cb2a",
    "runtime/src/aggregates/buffers.rs": "bc4132dce658a07491c7d277c39201fce08f00e76466d552e3045d53b73ef866",
    "runtime/src/aggregates/flatten.rs": "1f080281f078c517355ef8d4bffa753c1418401692abf129243211f7720f04c3",
    "runtime/src/aggregates/hash.rs": "72c8b18b3eae9604a81e92318bcf3714ef5f2041b2c1921e41b83bec9c6a09bf",
    "runtime/src/aggregates/json.rs": "ad427d52a3cf5dca2ff30394d4e4ec98d7701a0d2b0637446e8420b5779a048f",
    "runtime/src/aggregates/layout.rs": "a8de3ab92dbe9746f11fceee8bd3093c80f66bdf147d2cefd6e1a7c39cc5db9f",
    "runtime/src/aggregates/leaves.rs": "7263964e32e83d2f2fd23abd3fa7f4f36b112bf4757aeb4ab2e19a8e62c6d0e6",
    "runtime/src/aggregates/limits.rs": "f689679d00d2cd5c917371cbb00fa68e1a2e3bb4eec75d8a93d8923528882311",
    "runtime/src/aggregates/merkle.rs": "c0c5b6953539fe33e7d2543c2ffcc4e3194a8300d2a6e798f4ad0795a7e70004",
    "runtime/src/aggregates/projection.rs": "a5960e19968410cbde61264c66e5908b511599ec65ad89feb415f56379ccb52d",
    "runtime/src/aggregates/render.rs": "f52ac315c6b83b49e2884bc52e293708d1a4d30d2370bf004c83f49d231d93e5",
    "runtime/src/aggregates/returns.rs": "8bae41bf7c69797a2c347e105ae23c3cd9a358dc722f44088bd9af73943bd4bd",
    "runtime/src/aggregates/source.rs": "5c3b00dcfea296f929b3c1f111ada1252548a786818f9bdcd5fec0299de35ee5",
    "runtime/src/aggregates/tests.rs": "6fa1e7ddaa51ee7e133b9419ae4cde185974b8f5f25c81c77faa081b917db15a",
    "runtime/src/aggregates/wire.rs": "549d8a4762e42581eef3404e2c78c08a667b36609be8ce9089dd43b9927886ce",
    "runtime/src/wipe.rs": "e3c266a73c26d9b960c84fc7b35ee7ffd82873e83d261f3dde5b2dab168a47ad",
    "runtime/src/aggregates.rs":
        "ebb5b6ec385dfb7fcb7c206a6bff0a025b6d782248b94324cd6951c5d8369b10",
    "scripts/proofs/SDKPairProviderControls.lean":
        "496c2d3982c20ea17e5d8730f6e930bee129a0a6ee6be0b669d31f0b5b5f85a4",
    "proofs/SDKPairObservers.lean":
        "5ffc5a43bc41b92f1cb76a3a949c3ca472b7bb60b7210990e04c4ce41504c842",
    "proofs/SDKPairWitnessControl.lean":
        "58608d562f6d7a9a9dd4b57d821d2c56d8fbd0f4dcde680a92b8f1ffd8ef20f6",
    "scripts/proofs/SDKPairWitnessControl.lean":
        "3de47d141ce8793acbb8b0490931af255fdd91d872c0270514fbe6ae8a1209a3",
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
    "runtime/tests/pair_callback_identity.rs":
        "2bfa71f7120d67fab9d79edd556d62cfd252b5a93dd86afff8f93b1038dd5519",
}
RETAINED = "docs/development/sdk-pair-provider.json"
REPORT = "f187b48a881a9e4bc3db0202947a0a00cc4262d748f2d2209a45891f4a68da59"
PROOFS = "4e3ca1f57bbe4915b9a2d623bc85ad18e6cd4b448c4994b1041bce70c1c13326"
PENDING = "d19f3991dce1654309e133ef36596172539c7b81eeaa9ec87b29950af23328ff"
OBSERVED = "e47619bc3cde1aaa801f2babaf9dd4c22cb5455bb8a91874f1a3ab3ca7a2c263"


def check_inputs():
    root = Path(__file__).resolve().parents[2]
    PARTS["check_parts"](root, SUPPORT)
    for path, digest in {SOURCE: SOURCE_SHA256, FRAME: FRAME_SHA256, RETAINED: REPORT, **SUPPORT}.items():
        VERIFIER["check"](root / path, digest)


def replay(directory, exporter):
    check_inputs()
    VERIFIER["check"](directory / "observed.jsonl", OBSERVED)
    VERIFIER["check"](directory / "pending.jsonl", PENDING)
    VERIFIER["audit_report"](directory, exporter, module="proofs.SDKPairPending",
                             stem="pair-provider", report_pin=REPORT,
                             model_pin=MODEL, proofs_pin=PROOFS)
    check_inputs()
    VERIFIER["check"](directory / "observed.jsonl", OBSERVED)
    VERIFIER["check"](directory / "pending.jsonl", PENDING)


if __name__ == "__main__":
    if len(sys.argv) != 3:
        raise SystemExit("usage: check-sdk-pair-provider.py DIRECTORY LEANEXPORT")
    replay(Path(sys.argv[1]), sys.argv[2])
