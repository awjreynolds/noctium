"""Replay the pair provider schedule and invocation journal."""
from pathlib import Path
import runpy
import sys

VERIFIER = runpy.run_path(str(Path(__file__).with_name("check-observer-export.py")))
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
    "runtime/src/control/completed_invocation_tests/guarded_journal.rs":
        "df763e31ee47e72c7ee96b7bba75dc13ca4df99a4bc6eb7bf7eb3d187dee3caf",
    "runtime/src/control/descriptor.rs":
        "3a19ad14a3119733073766c9ddf8269a06e1d845e65ad7cefc7329518c545487",
    "runtime/src/control/limits.rs":
        "ca57617fd9776094e116d6a35b7d2695bbbbe17089f4fc09293d61c4f43cd8b6",
    "runtime/src/control/operations/bytes.rs":
        "1b64e610b96e3371980be05f270c61969eb8e73cfa03b89c7124fbf11ef85591",
    "runtime/src/control/operations/curves.rs":
        "36c92b57333c804da763e8361de927bc1f63fbb1e0eda23d336592a0d643fc3d",
    "runtime/src/control/operations/fab.rs":
        "68609eb7c755ae0109c70c168194a94bc9c9e16341f5615ed104af8c83e97455",
    "runtime/src/control/operations.rs":
        "47b58e343f94d08f4293f92eaa434acbdf05a335d25b407c9c0acacbbf9c09b3",
    "runtime/src/control/response.rs":
        "dc072338c9f20a0ff3206a2b8305fa8075f5dfa3af350e837b53e48441d84847",
    "runtime/src/control/target.rs":
        "592c0c981e7952fd94e137a91d9a735a52a359fc24ab0400f0b6d997cf0f440e",
    "runtime/src/control/types.rs":
        "5e60a38748e7a32ac442d030b6dca379fb481b2d7aeba228546381a48fe7c80e",
    "runtime/src/control/value_wire.rs":
        "826a586cd3de6bb2a0bf905d7cc46d781a6d03e709c24f07da520b406c465a88",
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
