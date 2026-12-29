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
FRAME_SHA256 = "471e37d18e1e6fc10b179cbd99edeebe6334edb68fb3f975e376c32279deaaf9"
SUPPORT = {
    "proofs/SDKPairPending.lean":
        "36b620b83103bb54b9b10f768a18508576cb9eb6fec59be6bdfac665f5fb971d",
    "scripts/proofs/SDKPairPending.lean":
        "97f00d91c1f473127da2e6917518865f2d7662d7b9a0499721295b9a7fcac069",
    "runtime/src/control.rs":
        "0773406b7efd9451a5bd20ce0c1463073c8bc352a1f670f1d01207fb44d435ae",
    "runtime/src/control/assertion.rs":
        "e967b773e72079148a878f40a5815abf29827aaa52e8865c39d32a21434e6c2b",
    "runtime/src/control/budget.rs":
        "7d033377da31fe9486ab26426394d24a3aa8c1b79bc97e95d62f3ca6ca853c60",
    "runtime/src/control/descriptor.rs":
        "3a19ad14a3119733073766c9ddf8269a06e1d845e65ad7cefc7329518c545487",
    "runtime/src/control/limits.rs":
        "ca57617fd9776094e116d6a35b7d2695bbbbe17089f4fc09293d61c4f43cd8b6",
    "runtime/src/control/native/binding.rs":
        "a9c49e3520d7a23f911e2de29a6320693fa7d2a660b6b6f1812075e3a16be661",
    "runtime/src/control/native/guard.rs":
        "9f188b4ad1b4aa7f57c9c57a99a17b140b4979cd56b55ed48f4264a0f3ba5b29",
    "runtime/src/control/native/impact_inputs.rs":
        "386b768f11d5ac66d81ef858fce70e093f552cbd6a7e47191eea5e24bcd08b5b",
    "runtime/src/control/native/ledger_boundaries.rs":
        "ff0ae691ff95af331bf949f697e0423a86f2ad3486f423c2e21fc7c12b6feca6",
    "runtime/src/control/native/ledger_calls.rs":
        "b758a0704d3e095d77288a7772dbd2e04682a782eabafc0724a9e80e68bd5476",
    "runtime/src/control/native/relation.rs":
        "0ecd600e4ba4613a11b8cb7a8fb8df4627fea32ac334d70bda8a2bd22790c625",
    "runtime/src/control/native/tests.rs":
        "fc4102d113db74d3d6f1f913506b73a6885fb92e6e37a476711a8d2ddcfb638a",
    "runtime/src/control/native.rs":
        "b8c1ae2843a013882e3e5687ff4ed8711addec8017cb5411297ac795737393f5",
    "runtime/src/control/operation_tests/bytes.rs":
        "ce142765d54b350b79dfefcb4ded5eb43b8366339fb8e5b836666848e25f9149",
    "runtime/src/control/operation_tests/curves.rs":
        "b42453f06b02d9dbf4d802ccac1172de549bd1341c564bedac77d3eeedf34044",
    "runtime/src/control/operation_tests/scalars.rs":
        "996d63ced65f789ee60e125a94751f9cab30196aa5c487bb23b5fcedee9cd8c5",
    "runtime/src/control/operation_tests.rs":
        "af6b3b843060683224fd28b2f1beea35868b1904ba1d2551f8b32e21634a149f",
    "runtime/src/control/operations/bytes.rs":
        "1b64e610b96e3371980be05f270c61969eb8e73cfa03b89c7124fbf11ef85591",
    "runtime/src/control/operations/curves.rs":
        "36c92b57333c804da763e8361de927bc1f63fbb1e0eda23d336592a0d643fc3d",
    "runtime/src/control/operations/fab.rs":
        "68609eb7c755ae0109c70c168194a94bc9c9e16341f5615ed104af8c83e97455",
    "runtime/src/control/operations.rs":
        "47b58e343f94d08f4293f92eaa434acbdf05a335d25b407c9c0acacbbf9c09b3",
    "runtime/src/control/plan/expressions.rs":
        "41d16582ca6e0b400ef0b458bb1d94b1b63d50eb86b4f891057d76cc22462987",
    "runtime/src/control/plan/loop_depth.rs":
        "8911c487bb4ad3abffee62cf90634d280ab63e70f15bf1bc64c8daa3103f6a38",
    "runtime/src/control/plan/statements.rs":
        "4ab85a765ecad058448c097a03ee059e7642127d280f8a613fd0fc3160e9fe17",
    "runtime/src/control/plan.rs":
        "785b1f28013a165f748f646a43331538127df64c6b23891a5c1d4fb0c8214f5a",
    "runtime/src/control/response.rs":
        "dc072338c9f20a0ff3206a2b8305fa8075f5dfa3af350e837b53e48441d84847",
    "runtime/src/control/session/advance.rs":
        "575cf8cde48a077459b1230bf09add47776f8881b02006c0ea3ade9447a872aa",
    "runtime/src/control/session/completed_invocation_tests/guarded_journal.rs":
        "df763e31ee47e72c7ee96b7bba75dc13ca4df99a4bc6eb7bf7eb3d187dee3caf",
    "runtime/src/control/session/completed_invocation_tests.rs":
        "3c646a93038f356a6c55236b1a3c9b8a424783b90cbc3db42cd15b1022bfaab1",
    "runtime/src/control/session/completion.rs":
        "e28f3e49ff88cd1f871e34e7f394c620318e262e79f11e9b499a518d467bc786",
    "runtime/src/control/session/constant_flow.rs":
        "caa15817ed4895cb1597ce3e8573ef4643de0a46f8ae25d70dba878168be66c6",
    "runtime/src/control/session/exchange.rs":
        "068cf90169cd38cbac63e0954af98f85b9ceaa5603b662d4e9baaf5c8a650f06",
    "runtime/src/control/session/native_inputs.rs":
        "3aac5b47fc5d4fab1029ab2b9fb83b0181ec2809ebec57dcaf8a7dffa37be09f",
    "runtime/src/control/session/start.rs":
        "917f749c0b6209d4d1425a7b2ae024abac0e88da2a5ac6498bffde0e7233631a",
    "runtime/src/control/session/step.rs":
        "5eb9c3792c9e057ee37b9f69618d6c0cd0e769f31987adf29a43190cc3fd870c",
    "runtime/src/control/session/task.rs":
        "8e46b0df34a657f436b0d72baa1493db5460ad2eb548c907cfcfe5120625e2e5",
    "runtime/src/control/session/tracked.rs":
        "1c73e52d1dfd2fa39a19f22c5df3b520fd574b578f3762ffdda95081137c8213",
    "runtime/src/control/session.rs":
        "d1e7da0e1c5222569939206530b06c8f313ae63eda199fb6607063e6daf591c7",
    "runtime/src/control/syntax.rs":
        "67b2fa77cdfe960bf5236ea1088a77286abd2deecd04c8708b4c91fd993d44c8",
    "runtime/src/control/target.rs":
        "592c0c981e7952fd94e137a91d9a735a52a359fc24ab0400f0b6d997cf0f440e",
    "runtime/src/control/test_support.rs":
        "c1214ae60bef971636a66ba0866bd7d9da6e65865646ea089e8663020c59d6b1",
    "runtime/src/control/types.rs":
        "5e60a38748e7a32ac442d030b6dca379fb481b2d7aeba228546381a48fe7c80e",
    "runtime/src/control/value_wire.rs":
        "826a586cd3de6bb2a0bf905d7cc46d781a6d03e709c24f07da520b406c465a88",
    "runtime/src/control/witness_artifacts.rs":
        "7dc25f4184e6d6ef8addf1ef3c21c79a893dfa1e56cd5a0c1a5d3f6f56b768cb",
    "runtime/src/aggregates/buffers.rs": "bc4132dce658a07491c7d277c39201fce08f00e76466d552e3045d53b73ef866",
    "runtime/src/aggregates/flatten.rs": "e0d31031e125d1e96089b90c08f1c3258299e304c6b80e40816faa95c373854f",
    "runtime/src/aggregates/hash.rs": "72c8b18b3eae9604a81e92318bcf3714ef5f2041b2c1921e41b83bec9c6a09bf",
    "runtime/src/aggregates/json.rs": "1cd88ccacb177d4c273af41e96df7e01f2127055e5e410c0d08a75d28cca1b4a",
    "runtime/src/aggregates/layout.rs": "d19f7566f309be1c678da07bb92e255a8e2776a1ac0dcd5640730b1bcf5d853a",
    "runtime/src/aggregates/leaves.rs": "7263964e32e83d2f2fd23abd3fa7f4f36b112bf4757aeb4ab2e19a8e62c6d0e6",
    "runtime/src/aggregates/limits.rs": "f689679d00d2cd5c917371cbb00fa68e1a2e3bb4eec75d8a93d8923528882311",
    "runtime/src/aggregates/merkle.rs": "c0c5b6953539fe33e7d2543c2ffcc4e3194a8300d2a6e798f4ad0795a7e70004",
    "runtime/src/aggregates/projection.rs": "228485f2def43259af70e5e03a3b4985a4eced3f3a8698c02b75ec6805a5cf75",
    "runtime/src/aggregates/render.rs": "c2a012ec5a5852ebd3e25669cb9bcbb1cf513845fa5f4e2e0cb278383b41aacb",
    "runtime/src/aggregates/returns.rs": "b62a05e4c219be1d43e4f4dd286fe9d768b0997b92f3f288fa98756baebb1bbd",
    "runtime/src/aggregates/source.rs": "5c3b00dcfea296f929b3c1f111ada1252548a786818f9bdcd5fec0299de35ee5",
    "runtime/src/aggregates/tests.rs": "6fa1e7ddaa51ee7e133b9419ae4cde185974b8f5f25c81c77faa081b917db15a",
    "runtime/src/aggregates/wire.rs": "e62f178a70c4d32ead35437f35a074174516fc7f768ae97b7231975a02bfc8b7",
    "runtime/src/wipe.rs": "e3c266a73c26d9b960c84fc7b35ee7ffd82873e83d261f3dde5b2dab168a47ad",
    "runtime/src/aggregates.rs":
        "63b09b129ea8a8f2d8154c502de80a30588b8d7afb8cc48efe3d14eaac665a95",
    "scripts/proofs/SDKPairProviderControls.lean":
        "496c2d3982c20ea17e5d8730f6e930bee129a0a6ee6be0b669d31f0b5b5f85a4",
    "proofs/SDKPairObservers.lean":
        "5ffc5a43bc41b92f1cb76a3a949c3ca472b7bb60b7210990e04c4ce41504c842",
    "proofs/SDKPairWitnessControl.lean":
        "58608d562f6d7a9a9dd4b57d821d2c56d8fbd0f4dcde680a92b8f1ffd8ef20f6",
    "scripts/proofs/SDKPairWitnessControl.lean":
        "b6ec726363525c80e48190e3321a92cf096123611e80d8bae4ef86651be9596f",
    "Noctium/Witness/Semantics.lean":
        "af3fbbe42d8db5a849f208190f0ca663fc5f4d3df8931bfcdc735ac7c17dec47",
    "runtime/tests/pair_callback_identity.rs":
        "f2336dbd1aeb0099dd6b3b6de1348f1c00f7402f9649453b87e0fa3928ff3da9",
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
