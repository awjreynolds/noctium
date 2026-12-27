#!/usr/bin/env python3
"""Check the redacted, proof-linked ConfidentialToken.mint case record.

This checker pins source, proof, profile, emitted artifact and historical
observation identities. The optional same-head mode launches the nonfunded
replays itself and checks their exit codes, safe markers and fresh artifact
bytes. The case remains pending until a live funded observer also passes on
that HEAD.
"""
from __future__ import annotations

import argparse
from functools import lru_cache
import hashlib
import json
from pathlib import Path
import re
import runpy
import subprocess
import sys
from typing import Any


ROOT = Path(__file__).resolve().parents[2]
compiler_digest = runpy.run_path(str(ROOT / "scripts/compiler_identity.py"))["compiler_digest"]
CHAIN = runpy.run_path(str(ROOT / "scripts/development_chain.py"))
REPORT = ROOT / "docs/development/confidential-token-mint-case.json"
CASE_ID = "noctium.confidential-token.mint.proof-linked.v1"
OPERATION = "OpenZeppelinPort.ConfidentialToken.mint"
CIRCUIT = "OpenZeppelinPort.creditPending"
AXIOMS = ["propext", "Classical.choice", "Quot.sound"]
BASIS_FILE_SHA256 = {
    "examples/openzeppelin/ConfidentialToken.lean": "0cae34e3734b76bcd3caa8f84ca18b0ad4bc1462f0ace1b1fa938af23dd53d95",
    "profiles/midnight-ledger-9-zkir-3.2.1-target.json": "02b4242c2561232daea1d7d1d29bde68f3157eb9eed8cfb037254a0013f40093",
    "proofs/ConfidentialTokenMintOperation.lean": "26d559aa4cb0e36beef396e9a125cbd280c2012078484541819ef3f9c7b557e0",
    "proofs/ConfidentialTokenMintSoundness.lean": "f256af177084b8622b5eec05fadbfd03485f53c008a072b2fc70b90c457cc3ab",
    "proofs/ConfidentialTokenMintProcessorSound.lean": "998f9b4d4fcabb79747b6718d9942cebae6517128bc7994d88847b54f3b20c9a",
    "proofs/ConfidentialTokenMintProcessorOperation.lean": "4c46963d6ed016a38ce9693109e88e6de76d1c3836cc5df6b3bffe32ba799530",
    "proofs/ConfidentialTokenMintChainObserver.lean": "57dcb0dc2c32377d71d0d245be687db7386952df5defc3745b118da15030112b",
    "scripts/proofs/check-confidential-token-mint.py": "b98faeadc644307505da9f6d581c84f462bb7c4851584daf120c1b4eb8b4eeda",
    "scripts/proofs/replay-confidential-token-mint.sh": "0c3d3db1b77a655df547a5a4a1cebdab1ac954e15db365e37bdc49b888e4ddab",
    "scripts/proofs/ConfidentialTokenMintProcessorAgreement.lean": "091ecfd44114153baed5cfba7a5b88eb68c2af46cf7bbe6d2d66df7a3cd56512",
    "scripts/proofs/replay-mint-processor-histories.sh": "6aaa83fff802c63239d9cda99c1fc7e17e8691b92ad6958b5625893fe0fbf675",
    "scripts/proofs/run-native-assurance.py": "32033c5db5977074dc7a50e9423a08efeca8735caaa0c99d305186dbc3831ad4",
    "runtime/tests/confidential_token.rs": "f011883bc21d6b12a5086a42d4cdf4b9242058190b42b50dc6c892ec535065c1",
}
# The case's file map remains bound to its historical basis revision. Reviewed
# live proof sources, assurance drivers, and funded adapter use separate pins.
BASIS_PROFILE = "profiles/midnight-ledger-9-zkir-3.2.1-target.json"
LEDGER_10_PROFILE = "profiles/midnight-ledger-10-zkir-4.0.0-rc.2-target.json"
LEDGER_10_PROFILE_SHA256 = "3fbf0838a7af4a60eed2ec47f8148c789ab5d3ab76f281a688ac38abe54be871"
CURRENT_FILE_SHA256 = {
    **{path: pin for path, pin in BASIS_FILE_SHA256.items() if path != BASIS_PROFILE},
    LEDGER_10_PROFILE: LEDGER_10_PROFILE_SHA256,
    "scripts/proofs/replay-confidential-token-mint-case.py":
        "92dfdb67714d65bd2544b6e2551029904e3764d38778abf826444b4eafa92a1d",
    "scripts/proofs/native/dust_projection.rs":
        "151fdbf8be6eac43d8a79f3d08e69ee384a477c16516c5e8f1d12bc1eeb83ae1",
    "scripts/proofs/native/settled_release.rs":
        "1ae4454ff98b01180a8c7063bb049c9cf5177841eaafe62305030cfa3c4e7cdf",
    "scripts/proofs/native/receipts.rs":
        "51c350e9ecc30e7b7e3eeb12fd7e62cf2d1b6d275e930ca777ffd3224c51b6a5",
    "proofs/ConfidentialTokenReviewedSettlement.lean":
        "c764a90584f7f9574c2dec77379aa81cdc5c155d1bea750ab5f8504294457f56",
    "proofs/ConfidentialTokenClaimObservation.lean":
        "2f4e715fabbfe9085a4a04ac09b7cf38fcc0ebac3d3e30822c610aa165e87670",
    "proofs/ConfidentialTokenClaimBinding.lean":
        "80fe611462bd33e12f4c8e2318dd5c2b88f3795fec6974ff58de3d483915c216",
    "scripts/proofs/native/funded_fields.rs":
        "594d96eca6367e10f37484abf5ccf71ca4ec41ee01d0163fe7e9fff24fbe3c72",
    "scripts/proofs/native/linked.rs":
        "eaaa025d521512a918422e41aaf29f80fdc0537d760786dca88441d1f20d344a",
    "scripts/proofs/native/harness.patch":
        "f1b10c676b5a1d5d41c010217f4191cc057a1001ba4c7fb26e585ed19a261edf",
    "runtime/src/assembly.rs":
        "982283be660941026cf8cd587245ae8f945e23770a4c514bf5361c35559afa70",
    "runtime/src/assembly/mint_parent_replay.rs":
        "f191497ddcd9697c035d517d9ac54f397c281d0456da161278081b827a3ff12e",
    "runtime/src/composition_wire.rs":
        "13b4351953fcf34e85faef62b9e99ee019aeb4f69d7f85ab6b9faf61c07f8ef8",
    "proofs/ConfidentialTokenMintComposition.lean":
        "c76c33144cee54b3961d7373fcfece0bea5a92644cac9cb2c74f7988c8392eb6",
    "scripts/proofs/MintParentReplay.lean":
        "a0dadce54d84bc45ed1eaa0ed142ff25f7954a3db6c5adea725c7b897e731b43",
    "scripts/proofs/test-mint-parent-replay.py":
        "59d57953c739fb593f6cd2d018f603a3a443e0007e28e6767708e8d293600862",
    "scripts/proofs/replay-mint-caller-native.sh":
        "837fcae9497f4c457dcfe57879fec00b2f34a88e4ffeba59532e917cc587ff96",
    "proofs/ConfidentialTokenMintFailureFrame.lean":
        "26d2d25ca7617f10bd020752c755d06d52c5c2e60d3116e2f42d793dc7d4cd7f",
    "proofs/ConfidentialTokenMintFreshSupply.lean":
        "a9b4c1ba89efd9c0598a8e63a29fdfad9470bea06e738eaf9576cf72382f87a3",
    "scripts/proofs/ConfidentialTokenMintFreshSupply.lean":
        "e8c1646dcc4b050ec29c692ab443244f4bf179eab6a5a61a537be51377f2f0ea",
    "scripts/proofs/ConfidentialTokenMintLinkedSuccessor.lean":
        "cd32938fefef913d3158f5a6db70ce4818ead80730eed1e578c111f565c183f6",
    "proofs/ConfidentialTokenMintNativeObservers.lean":
        "5851193bdc0c6597cd9795be4547da54e0d1e19eeea73fbd80fbf265d8cccf9e",
    "scripts/proofs/ConfidentialTokenMintLinkedObservers.lean":
        "a829b9d4bc41eba14b9b9a3e0db949f6a3d75c556b8be79e2da530acc2700ad6",
    "proofs/ConfidentialTokenMintSuccessor.lean":
        "2cfbc1ebf02c14923ce4fc5e642feb53d2fa747717de5a80bf87b677c793f643",
    "scripts/proofs/ConfidentialTokenMintSuccessor.lean":
        "ff580cb9cc1317ada89ff93fd5b0ca94d0ef0aeda79d0080ce56e7dacfcb37ba",
    "scripts/proofs/check-owner-mint-fields.py":
        "0f4f9deff67cf1a28302d20ca9219beeab76dcb68169773a94c1d7df16626e22",
    "scripts/proofs/ConfidentialTokenMintLinkedAgreement.lean":
        "0bc014177b4718abe0ae4e07ef78125fb5e4ee367b54a4dd6ce7467df3f7a044",
    "proofs/ConfidentialTokenClaimProcessor.lean":
        "2ef7b8f6e80732df7afd48a6a4526bd7e2c53e3f869f25489f0b5562a7132e18",
    "scripts/proofs/ConfidentialTokenMintProcessorAgreement.lean":
        "ca821c0b19487349f347edea4131565b6a8e64dee33aba57b044647df48a6ad5",
    "proofs/ConfidentialTokenMintProcessorCases.lean":
        "eaca85c199926d060d52f07874c336973137d6ff14915f00a0d06da23a464689",
    "runtime/examples/mint_processor_oracle.rs":
        "8585b61859486acfb2454832fe68100a24651fb3b163c0df124060bce3d17316",
    "examples/openzeppelin/ConfidentialToken.lean":
        "505da74751bf46c35cbb46c694b7f956fa691380201217639ec94637ab91b153",
    "scripts/proofs/check-confidential-token-mint.py":
        "d677653acaf2c505be5152780df196006261bd3af7a24a96d83523b1e3f84d46",
    "scripts/proofs/replay-confidential-token-mint.sh":
        "1d5458e34bf7fcb49e7818a1c707f6a9bf38083c9dc134a4c03dd914553916b8",
    "scripts/proofs/run-native-assurance.py":
        "6a0f0d7c53643ccb197b62304242f37a2f8f9d754880e1b860ba5c42921aea8c",
    "runtime/tests/confidential_token.rs":
        "48771becb32c2490b167ff31f3c6b8e58c7f270396e02bd459582edffd80e597",
    "proofs/ConfidentialTokenMintOperation.lean":
        "b9a48dcb4605cde8c789a43b22eff580f36abe5b09f5f36c7fe67adc02778132",
    "proofs/ConfidentialTokenMintSoundness.lean":
        "f256af177084b8622b5eec05fadbfd03485f53c008a072b2fc70b90c457cc3ab",
    "scripts/proofs/replay-mint-processor-histories.sh":
        "b5e0b4b2a1ae1dd189b03b1bdf9a7e52d95e32a7f758e412f19eff524b34c078",
    "scripts/proofs/ConfidentialTokenRewriteChecks.lean":
        "f24e5b021bac8eb33ad29724ac23b098b245bb457995bef7026bae1427b2c1f8",
    "proofs/ConfidentialTokenMintProcessorComparison.lean":
        "3878b7353a6e63c637ddae97455707b410db6f7d4c92e47841fc1dc69edfdfc8",
    "proofs/ConfidentialTokenMintProcessorReuse.lean":
        "47856350eede8de00da4ca24211a93c38665099ce154ddf3b985bc78f0c3bf54",
    "proofs/ConfidentialTokenMintProcessorChecks.lean":
        "0014bd0817e1203b173da04027850cbc69784ca6e1e9c907501887a905504079",
    "proofs/BoundedScalarsProcessorReuse.lean":
        "8681e8d4ccd7417fd7455a7917f2bf5f49237f90a7944ec46dbf290cc1d13695",
    "examples/BoundedScalars.lean":
        "5777e0bfef7818517c9f83e1c65212460066b05a9adac49335118026645d6e27",
    "Noctium/Backend/RangeDedup.lean":
        "23e567fda235a8194fe53b9fd65a339710e9d6198c83c4e6b2239306909b1a17",
    "Noctium/Verification/RangeDedup.lean":
        "3a865b3a0d58b03b890a2f4be91af0453a20711886d6e2c8e5a4fb286b268eb8",
    "Noctium/Verification/BoundedScalarsRelation.lean":
        "2c4fa2ec1865a556b95a793bed85d9e3680f3cb09e0f41285403a8dfeaedbed2",
    "scripts/proofs/mint-source-closure.sh":
        "123fcd6495a30b7f050fd2dc11886b4beea95b1efc5776656e34d22f32807ad5",
    "scripts/proofs/ConfidentialTokenMintReplay.lean":
        "33c650d56b526e8a8dc8503ffe65fb52bd9e835f25c80f7922bb2761d61b307c",
    "scripts/proofs/native/history.rs":
        "d1a412212b2cdf214b58be9a7f241deaae80c4a1645e92357185615fa49d5a06",
    "proofs/ConfidentialTokenMintRustPoint.lean":
        "78b48d9d3632bc381060a3f7c8f226b2caf9028ecdf4774b6eb9ffa765f0b291",
    "proofs/ConfidentialTokenMintRustWrites.lean":
        "e36a14a6305b06b6113dd2bf827fc2806ed5a0ff4a2a7666eeba8c39824e32e3",
    "proofs/ConfidentialTokenMintTaggedMemory.lean":
        "4da3566ba9c061e73d8f6cd3d60615a3d8817fc1e5793e333bcc7f5e99873ead",
    "proofs/ConfidentialTokenMintRelation.lean":
        "47b1b50f7ff6df50f31601286f1ca3afdf41507bc87380b837a637050557be1b",
    "proofs/ConfidentialTokenMintWireStep.lean":
        "5312fd2de4dd56f924e0383aeb6c202de19e7ff71fa528fb7120126dca9b04f4",
    "proofs/ConfidentialTokenMintDecoderSSA.lean":
        "b5e620bf2875ec138ad4c49bfabedb6b9159bfa7945c3139ea817fe2279ec58b",
    "proofs/ConfidentialTokenMintDecoderWidths.lean":
        "7a7a339921d460e2337993813c1712ba791c9d299c5b36aed05ec27139c1e33b",
    "proofs/ConfidentialTokenMintRustImpactCompleteness.lean":
        "40bf76735c4b729541e6da0a84d6c70418c27480c6e3c6dfd74fe6f8caeb798d",
    "proofs/ConfidentialTokenMintByteBits.lean":
        "1a641201d2e4f303253ee7ac9a83e108797cf1cddf280f2e0a3ba9ba5489eb10",
    "proofs/ConfidentialTokenMintRustBits.lean":
        "2f7fb26a352a82b45c99c9de23535936c43aad1ed17b23909821f34c782ab83f",
    "proofs/ConfidentialTokenMintOracleStep.lean":
        "38c4a8f66b3fc6b5800b59f12fca9d7c430a85eafe8c477be9302ec25837e771",
    "proofs/ConfidentialTokenMintJubjubConversion.lean":
        "d4a2113e721b7b418aefbd7d766cd12ed2a03871d29f108c5bb788733af9bb2f",
    "proofs/ConfidentialTokenMintRustScalar.lean":
        "5582d49c9f6b82a90960034efd130fe1e515dd2909bbc5390f0e700ed7ed2861",
    "proofs/ConfidentialTokenMintVMValues.lean":
        "51cc616fa0ec5c7e482ffc561beaad2189ee1bde1781fa3f4efadfdd23e4a489",
    "proofs/ConfidentialTokenMintVMReverse.lean":
        "5a7f590a4596f842ced11379c9231f796da7fa8d059ce57e171082ef2126aa37",
    "proofs/ConfidentialTokenMintProcessorStatement.lean":
        "fedd46ece985dceb45acf3f8e3c80078d5d7252262a0eb5316d1676ddf3b723c",
    "proofs/ConfidentialTokenMintRustDigest.lean":
        "4eda59920c8abfdff89b139f1c323137e593f06a06dc41da31a43671638c5b01",
    "proofs/ConfidentialTokenMintBitProcessor.lean":
        "960475b3d92bfe35e813e38d5dbf41b622b3ef130010191ff047d8a8d0d3a9c3",
    "proofs/ConfidentialTokenMintInputCursors.lean":
        "7b14b273c8f3375a5e6b3517c6ef75c01198dcc5fc8070cd37a20a188a2093b5",
    "proofs/ConfidentialTokenMintPartialImpact.lean":
        "f4b61d54edf603322aeb287adb6ac08001d8078befb3bdc8a7ddd38f90dc69b6",
    "proofs/ConfidentialTokenMintProcessorReplay.lean":
        "4802252eb71510f7e9e4f2a29d4e23e976355a47a54dfc8d72a6112d6ad2afb3",
    "proofs/ConfidentialTokenMintCompilerImpact.lean":
        "4e2a21331e07b7d46f09688525bcfba87528208187d80ea727953ec31ab09092",
    "proofs/ConfidentialTokenMintComparison.lean":
        "cd555a5b4ea0f547c0a98117597192ccfa04da5bc06db9127cd636c491612550",
    "scripts/proofs/replay-confidential-token-funded-public.py":
        "f34412da278cb02174e1b5c43e078f82579f29c19e16aae2104caaa83a895a7b",
    "proofs/ConfidentialTokenMintGuardCompleteness.lean":
        "2f8159cea28d6b99165f31c945591041ed6a8270cb097dbd9aeda7e1c04ebb22",
}
HISTORICAL_GUARD_REPAIR_SHA256 = (
    "50baffe8ca37b46cc567cb03bef6596050806d4166f9d91c3896b5ea30888233"
)
BASIS_ARTIFACT_SHA256 = {
    "noctium.json": "143108c4c373c973e0bede2e28f3dbe4edac23dbd4c64bf56b740e5a927f1f53",
    "OpenZeppelinPort.ConfidentialToken.mint.impact.json": "665f043814838dcfcbb6d2b9092c28618745745a5d45f3052252346cedf1c0b0",
    "OpenZeppelinPort.ConfidentialToken.mint.zkir": "b4d9c814a7ba02e90d2ae05a8b6617f16b16be9f158e4999c4e0f3a48e2a153e",
    "OpenZeppelinPort.ConfidentialToken.mint.witness.json": "ff211cb8d3b674e734e0c33c64c5279181b957cbef76457ec29810136aafdddd",
    "OpenZeppelinPort.ConfidentialToken.mint.witness.control.json": "1368771e764e41629e54739a1d62f3f3da5eba996baef68cd9ae5370faf49052",
}
ARTIFACT_SHA256 = {
    "noctium.json": "0e1fdeb10aef38e80d89fb0e3024db637b11459ed37ddbe19a547e7829d70e6f",
    "OpenZeppelinPort.ConfidentialToken.mint.impact.json": "d064281e5d7e2085246351c85379a8190086e481725df30442055bdb9fa1385b",
    "OpenZeppelinPort.ConfidentialToken.mint.zkir": "e883e2521fbf62afc304cc820ad823adde4e98e4de59e051b6687374c1980ea5",
    "OpenZeppelinPort.ConfidentialToken.mint.witness.json": "9240e3f9908fcce4ecbc5d375de9bc058af8244658d31e5440c75579a994e804",
    "OpenZeppelinPort.ConfidentialToken.mint.witness.control.json": "d530ac536ad6b6f0a5a57d6513c9a29b48f7e8a4002195d4ed40fcf69e285bf5",
}
MINT_CHECKER_PINS = {
    "examples/openzeppelin/ConfidentialToken.lean": CURRENT_FILE_SHA256[
        "examples/openzeppelin/ConfidentialToken.lean"],
    LEDGER_10_PROFILE: LEDGER_10_PROFILE_SHA256,
    **ARTIFACT_SHA256,
}
ARTIFACT_EXPECTED_REJECTIONS = [
    "examples/openzeppelin/ConfidentialToken.lean",
    LEDGER_10_PROFILE,
    "noctium.json",
    "OpenZeppelinPort.ConfidentialToken.mint.impact.json",
    "OpenZeppelinPort.ConfidentialToken.mint.zkir",
    "OpenZeppelinPort.ConfidentialToken.mint.witness.json",
    "OpenZeppelinPort.ConfidentialToken.mint.witness.control.json",
    "control_as_witness",
]
REVIEW_CONTEXT = {
    "releaseAssuranceProfile": "profiles/foundation-source-v1.json",
    "releaseAssuranceProfileSha256": "88df647b2315e8b865ac498e3f93e4834a0c26e774d277145fa7a7517a793af3",
    "scope": "This historical case records a Ledger 9 run. Its mint circuit target is the separate target profile below.",
}
SOURCE_POLICY = {
    "sourceFile": "examples/openzeppelin/ConfidentialToken.lean",
    "sourceSha256": BASIS_FILE_SHA256["examples/openzeppelin/ConfidentialToken.lean"],
    "sourceTheorem": "OpenZeppelinPort.ConfidentialTokenMintSupply.mint_operation_success",
    "creditTheorem": "OpenZeppelinPort.ConfidentialTokenMintSupply.mint_recipient_credit",
    "processorTheorem": "OpenZeppelinPort.ConfidentialTokenMintProcessorOperation.checked_processor_credits_recipient",
    "effects": [
        {"statePath": "totalSupply", "write": "entering supply + input.value"},
        {"statePath": "pending[recipient]",
         "write": "ciphertext produced by source mint circuit",
         "decryptedIncrease": "input.value"},
    ],
    "linkedAmount": "Both postconditions use the same input.value.",
    "premises": [
        "decoded ZKIR and exact artifact checks pass",
        "typed Lean processor run is admitted and runFinished succeeds",
        "evaluation modulus equals the source field modulus",
        "registered recipient key and entering pending record come from AccountReads",
        "totalSupply cell is well formed and its entering value is within UInt128",
        "explicit Jubjub encryption model relates the recipient key to the private secret",
        "prior pending ciphertext decrypts to oldAmount and oldAmount is covered by entering supply",
        "memo capacity and source ledger reads satisfy the source theorem premises",
    ],
    "axioms": AXIOMS,
    "claimLimit": "The theorem composes the typed Lean processor with source semantics. It does not prove universal compiled Rust VM refinement.",
}
HISTORY_VARIANTS = [
    "memo-absent/epoch-absent",
    "memo-absent/epoch-present",
    "memo-present/epoch-absent",
    "memo-present/epoch-present",
]
PROCESSOR_MUTATIONS = [
    "altered-oracle-response", "changed-active-field", "missing-public-input",
    "extra-public-input", "missing-private-input", "extra-private-input",
    "missing-active-input", "extra-active-input",
]
RECEIPT_SHA256 = "19e738aa15c70e721feea764415f7fd9867c8fcd14562fb8a4910536b11f6359"
CALLER_STATE_SHA256 = "6f48ea25d190d6a3bfb4b77356dc7e1e26e8efbdcf77d93e2ed5b4066bc5798f"
TOKEN_STATE_SHA256 = "24b4ee8ece4e56eb3521b3cf9a8015deac108d52ceeb4f7cc990c9071f3ae3eb"
REVISION = re.compile(r"[0-9a-f]{40}\Z")


class CaseError(ValueError):
    """The case record is stale, malformed, or claims unsupported evidence."""


def require(condition: bool, code: str) -> None:
    if not condition:
        raise CaseError(code)


def digest(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def unique_object(pairs: list[tuple[str, Any]]) -> dict[str, Any]:
    result: dict[str, Any] = {}
    for key, value in pairs:
        if key in result:
            raise CaseError(f"duplicate_json_key:{key}")
        result[key] = value
    return result


def load_report(path: Path) -> dict[str, Any]:
    require(not path.is_symlink() and path.is_file(), "report_missing_or_symlinked")
    try:
        value = json.loads(path.read_text(encoding="utf-8"), object_pairs_hook=unique_object)
    except (OSError, UnicodeDecodeError, json.JSONDecodeError) as error:
        raise CaseError("report_json_invalid") from error
    require(isinstance(value, dict), "report_root_not_object")
    return value


def checked_file(root: Path, relative: str) -> bytes:
    path = root / relative
    require(not path.is_symlink() and path.is_file(), f"file_missing_or_symlinked:{relative}")
    resolved = path.resolve()
    require(resolved.is_relative_to(root.resolve()), f"file_escapes_repository:{relative}")
    return path.read_bytes()


@lru_cache(maxsize=128)
def git_blob_sha(root_string: str, revision: str, relative: str) -> str:
    require(REVISION.fullmatch(revision) is not None, "revision_malformed")
    try:
        result = subprocess.run(
            ["git", "show", f"{revision}:{relative}"], cwd=root_string,
            check=True, stdout=subprocess.PIPE, stderr=subprocess.DEVNULL,
        )
    except (OSError, subprocess.CalledProcessError) as error:
        raise CaseError(f"revision_file_unavailable:{revision}:{relative}") from error
    return digest(result.stdout)


def same_hashes(value: Any, expected: dict[str, str], code: str) -> None:
    require(isinstance(value, dict) and value == expected, code)


def validate_case(case: dict[str, Any], root: Path = ROOT,
                  artifacts_dir: Path | None = None) -> dict[str, Any]:
    expected_top = {
        "schemaVersion", "caseId", "status", "basisRevision", "reviewContext", "operation", "files",
        "artifacts", "processorProofReplay", "processorHistoryReplay",
        "fundedObserverReplay", "sameHeadReplay", "scopeLimits",
    }
    require(set(case) == expected_top, "report_fields_mismatch")
    require(isinstance(case["schemaVersion"], int)
            and not isinstance(case["schemaVersion"], bool)
            and case["schemaVersion"] == 1 and case["caseId"] == CASE_ID,
            "case_identity_mismatch")
    revision = case["basisRevision"]
    require(isinstance(revision, str) and REVISION.fullmatch(revision) is not None,
            "basis_revision_malformed")
    require(case["reviewContext"] == REVIEW_CONTEXT, "review_context_profile_mismatch")
    require(git_blob_sha(str(root), revision, REVIEW_CONTEXT["releaseAssuranceProfile"])
            == REVIEW_CONTEXT["releaseAssuranceProfileSha256"],
            "basis_release_profile_mismatch")

    same_hashes(case["files"], BASIS_FILE_SHA256, "file_digest_map_mismatch")
    for relative, expected in CURRENT_FILE_SHA256.items():
        require(digest(checked_file(root, relative)) == expected,
                f"stale_file:{relative}")
    for relative, expected in BASIS_FILE_SHA256.items():
        require(git_blob_sha(str(root), revision, relative) == expected,
                f"basis_revision_file_mismatch:{relative}")

    operation = case["operation"]
    require(isinstance(operation, dict)
            and set(operation) == {"entrypoint", "circuit", "sourcePolicy"}
            and operation["entrypoint"] == OPERATION
            and operation["circuit"] == CIRCUIT,
            "operation_identity_mismatch")
    require(operation["sourcePolicy"] == SOURCE_POLICY, "source_policy_or_write_mismatch")

    artifacts = case["artifacts"]
    expected_artifacts = {
        "targetProfileSha256": BASIS_FILE_SHA256[BASIS_PROFILE],
        "compilerManifestSha256": BASIS_ARTIFACT_SHA256["noctium.json"],
        "impactSha256": BASIS_ARTIFACT_SHA256[
            "OpenZeppelinPort.ConfidentialToken.mint.impact.json"],
        "zkirSha256": BASIS_ARTIFACT_SHA256["OpenZeppelinPort.ConfidentialToken.mint.zkir"],
        "witnessSha256": BASIS_ARTIFACT_SHA256[
            "OpenZeppelinPort.ConfidentialToken.mint.witness.json"],
        "controlSha256": BASIS_ARTIFACT_SHA256[
            "OpenZeppelinPort.ConfidentialToken.mint.witness.control.json"],
        "checkerResult": "passed",
        "checkerResultScope": "source and emitted artifact byte identity only",
        "rejectedSubstitutions": [
            "examples/openzeppelin/ConfidentialToken.lean",
            BASIS_PROFILE,
            "noctium.json",
            "OpenZeppelinPort.ConfidentialToken.mint.impact.json",
            "OpenZeppelinPort.ConfidentialToken.mint.zkir",
            "OpenZeppelinPort.ConfidentialToken.mint.witness.json",
            "OpenZeppelinPort.ConfidentialToken.mint.witness.control.json",
            "control_as_witness",
        ],
    }
    require(artifacts == expected_artifacts, "artifact_or_profile_digest_mismatch")
    require(REVISION.fullmatch(revision) is not None, "basis_revision_malformed")

    checker = runpy.run_path(str(root / "scripts/proofs/check-confidential-token-mint.py"))
    checker_pins = checker["PINS"]
    require(checker["PROFILE"] == LEDGER_10_PROFILE and checker_pins == {
        checker["SOURCE"]: CURRENT_FILE_SHA256[checker["SOURCE"]],
        LEDGER_10_PROFILE: LEDGER_10_PROFILE_SHA256,
        checker["MANIFEST"]: ARTIFACT_SHA256[checker["MANIFEST"]],
        checker["IMPACT"]: ARTIFACT_SHA256[checker["IMPACT"]],
        checker["ZKIR"]: ARTIFACT_SHA256[checker["ZKIR"]],
        checker["WITNESS"]: ARTIFACT_SHA256[checker["WITNESS"]],
        checker["CONTROL"]: ARTIFACT_SHA256[checker["CONTROL"]],
    }, "mint_checker_pin_mismatch")
    if artifacts_dir is not None:
        for filename in ARTIFACT_SHA256:
            path = artifacts_dir / filename
            require(not path.is_symlink() and path.is_file(),
                    f"emitted_artifact_missing_or_symlinked:{filename}")
            require(digest(path.read_bytes()) == ARTIFACT_SHA256[filename],
                    f"stale_emitted_artifact:{filename}")

    proof = case["processorProofReplay"]
    require(proof == {
        "status": "passed_historical",
        "executionCommit": "e0c08b36d8df3f53306f7fcf34c2bef5ffc024b9",
        "workingTreeContentCommit": "21f5d115c014c440819702d4d8b5c9501f42d7a1",
        "workingTreeWasDirty": True,
        "changedFilesAtExecution": [
            "proofs/ConfidentialTokenMintProcessorOperation.lean",
            "scripts/proofs/replay-confidential-token-mint.sh",
        ],
        "verificationModulesRebuilt": 100,
        "theoremChecksPassed": 2973,
        "typedProcessorRows": 317,
        "axioms": AXIOMS,
        "rawReplayLogRetained": False,
    }, "processor_proof_result_mismatch")
    for relative in proof["changedFilesAtExecution"]:
        require(git_blob_sha(str(root), proof["workingTreeContentCommit"], relative)
                == BASIS_FILE_SHA256[relative],
                f"processor_content_commit_mismatch:{relative}")
    guard_repair = "proofs/ConfidentialTokenMintGuardCompleteness.lean"
    require(git_blob_sha(str(root), proof["executionCommit"], guard_repair)
            == HISTORICAL_GUARD_REPAIR_SHA256, "processor_guard_repair_mismatch")

    history = case["processorHistoryReplay"]
    expected_history = {
        "status": "passed_historical",
        "historyCommit": "237e33f94b07603509494334eca43b6d5e4c818e",
        "caseDigestSha256": "f88703e21ca544b78f0e875b1ff0e7de46fbc213e30b2b3aa2da365e507f77b9",
        "srsDegreeK": 15,
        "historyCount": 4,
        "historyVariants": HISTORY_VARIANTS,
        "activeOperationsByHistory": [75, 71, 71, 67],
        "proofPublicFieldsPerHistory": 300,
        "proofSkipPositionsPerHistory": 75,
        "processorRows": 317,
        "leanRustFieldAndSkipComparisonsPassed": True,
        "processorMutationsRejected": PROCESSOR_MUTATIONS,
        "casePayloadsRetained": False,
    }
    require(history == expected_history, "processor_history_result_mismatch")
    history_paths = (
        "examples/openzeppelin/ConfidentialToken.lean",
        BASIS_PROFILE,
        "scripts/proofs/check-confidential-token-mint.py",
        "scripts/proofs/ConfidentialTokenMintProcessorAgreement.lean",
        "scripts/proofs/replay-mint-processor-histories.sh",
    )
    for relative in history_paths:
        require(git_blob_sha(str(root), history["historyCommit"], relative)
                == BASIS_FILE_SHA256[relative],
                f"history_commit_mismatch:{relative}")

    observer = case["fundedObserverReplay"]
    expected_observer = {
        "status": "passed_historical",
        "replayCommit": "90eb9672648abb9147d3a344e83682e3a8b344b0",
        "sourceSha256": BASIS_FILE_SHA256["examples/openzeppelin/ConfidentialToken.lean"],
        "receiptSha256": RECEIPT_SHA256,
        "finalizedInclusionHeights": [6, 9, 13, 17],
        "distinctTransactions": 4,
        "callerStateSha256": CALLER_STATE_SHA256,
        "tokenStateSha256": TOKEN_STATE_SHA256,
        "receiptMutationsRejected": 7,
        "rawReceiptRetained": False,
        "network": "isolated local development chain",
        "claimLimit": "These hashes summarize the completed local replay. The raw receipt payload was removed after checking. This does not certify a public deployment or release chain.",
    }
    require(observer == expected_observer, "funded_receipt_or_state_mismatch")
    observer_paths = (
        "examples/openzeppelin/ConfidentialToken.lean",
        BASIS_PROFILE,
        "proofs/ConfidentialTokenMintChainObserver.lean",
        "scripts/proofs/run-native-assurance.py",
        "runtime/tests/confidential_token.rs",
    )
    for relative in observer_paths:
        require(git_blob_sha(str(root), observer["replayCommit"], relative)
                == BASIS_FILE_SHA256[relative],
                f"observer_commit_mismatch:{relative}")

    same_head = case["sameHeadReplay"]
    require(isinstance(same_head, dict)
            and set(same_head) == {
                "status", "requiredRuns", "revision", "processorOutputSha256",
                "historyOutputSha256", "fundedOutputSha256", "claimBlocker",
            }, "same_head_replay_shape_mismatch")
    require(same_head["requiredRuns"] == [
        "processor-proof", "processor-history", "current-artifacts", "funded-observer",
    ], "same_head_required_run_set_mismatch")
    require(same_head["status"] == "pending"
            and case["status"] == "pending_exact_head_replay",
            "same_head_claim_requires_retained_replay_outputs_and_current_artifact_bytes")
    if same_head["status"] == "pending":
        require(same_head["claimBlocker"] == (
            "Passed stays disabled until proof, history, current-artifact and live funded observer replays all pass on the same HEAD.")
                and all(same_head[name] is None for name in (
                    "revision", "processorOutputSha256", "historyOutputSha256",
                    "fundedOutputSha256")),
                "pending_same_head_state_mismatch")
        result_status = "pending_exact_head_replay"

    require(case["scopeLimits"] == [
        "Four concrete K15 histories do not establish arbitrary Rust processor refinement.",
        "Typed Lean processor soundness remains conditional on Admission and successful runFinished.",
        "Native ledger behavior is evidenced by one isolated local funded replay with public receipt hashes; no production or public network deployment is claimed.",
        "Private proof inputs, witness tapes, key material, proof bytes and raw receipt payloads are not retained in this case.",
    ], "scope_limit_mismatch")
    return {
        "status": result_status,
        "caseId": CASE_ID,
        "basisRevision": revision,
        "sourceAndProofFilesChecked": len(CURRENT_FILE_SHA256),
        "emittedArtifactPayloadChecked": artifacts_dir is not None,
        "historicalProcessorHistories": 4,
        "historicalFundedReceipts": 4,
        "sameHeadConformance": result_status == "passed",
        "rawReceiptsRetained": False,
    }


def validate_nonfunded_record(evidence: dict[str, Any]) -> dict[str, Any]:
    """Check the sanitized proof, history and compiler record without asserting live HEAD."""
    expected_top = {
        "schemaVersion", "status", "revision", "runs", "fundedObserver",
        "freshArtifactSha256", "worktreeCleanAtEnd",
    }
    require(isinstance(evidence, dict) and set(evidence) == expected_top,
            "same_head_evidence_fields_mismatch")
    revision = evidence["revision"]
    require(isinstance(revision, str) and REVISION.fullmatch(revision) is not None,
            "same_head_revision_malformed")
    require(isinstance(evidence["schemaVersion"], int)
            and not isinstance(evidence["schemaVersion"], bool)
            and evidence["schemaVersion"] == 1
            and evidence["status"] == "pending_funded_observer"
            and evidence["worktreeCleanAtEnd"] is True,
            "same_head_nonfunded_evidence_incomplete")
    require(evidence["fundedObserver"] == {
        "status": "pending", "sameHeadResultSupplied": False,
    } and evidence["fundedObserver"]["sameHeadResultSupplied"] is False, "funded_observer_must_remain_pending")

    runs = evidence["runs"]
    require(isinstance(runs, dict) and set(runs) == {
        "processorProof", "processorHistory", "freshArtifacts", "artifactChecker",
    }, "same_head_run_set_mismatch")
    for name in runs:
        require(isinstance(runs[name], dict)
                and isinstance(runs[name].get("exitCode"), int)
                and not isinstance(runs[name].get("exitCode"), bool)
                and runs[name]["exitCode"] == 0,
                f"same_head_run_failed:{name}")
    require(runs["processorProof"] == {
        "exitCode": 0,
        "stdoutMarkers": {"mintArtifactChecksAndRejectionControls": "passed"},
    }, "same_head_proof_marker_mismatch")
    require(runs["processorHistory"] == {
        "exitCode": 0,
        "stdoutMarkers": {
            "rustHistoryRows": 4,
            "leanRustCaseComparisons": 4,
            "processorMutationControls": 8,
            "casePayloadsRetained": False,
        },
    } and runs["processorHistory"]["stdoutMarkers"]["casePayloadsRetained"] is False,
            "same_head_history_marker_mismatch")
    require(runs["freshArtifacts"] == {"exitCode": 0},
            "same_head_artifact_emission_failed")
    require(runs["artifactChecker"] == {
        "exitCode": 0,
        "stdoutMarkers": {
            "checkerStatus": "passed",
            "rejectedSubstitutions": ARTIFACT_EXPECTED_REJECTIONS,
        },
    }, "same_head_artifact_checker_marker_mismatch")
    require(evidence["freshArtifactSha256"] == ARTIFACT_SHA256,
            "same_head_fresh_artifact_bytes_mismatch")

    return {
        "status": "pending_funded_observer",
        "caseStatus": "pending_exact_head_replay",
        "revision": revision,
        "processorProofExitCode": runs["processorProof"]["exitCode"],
        "processorHistoryExitCode": runs["processorHistory"]["exitCode"],
        "artifactEmissionExitCode": runs["freshArtifacts"]["exitCode"],
        "artifactCheckerExitCode": runs["artifactChecker"]["exitCode"],
        "freshArtifactSha256": evidence["freshArtifactSha256"],
        "fundedObserver": "pending",
        "rawHistoryPayloadsRetained": False,
    }


def validate_replay_evidence(evidence: dict[str, Any], root: Path = ROOT) -> dict[str, Any]:
    """Validate the runner's bounded, sanitized same-HEAD result."""
    reviewed = validate_nonfunded_record(evidence)
    revision = reviewed["revision"]
    try:
        head = subprocess.run(
            ["git", "rev-parse", "--verify", "HEAD"], cwd=root, check=True,
            text=True, stdout=subprocess.PIPE, stderr=subprocess.DEVNULL,
        ).stdout.strip()
        status = subprocess.run(
            ["git", "status", "--porcelain=v1", "--untracked-files=all"], cwd=root,
            check=True, text=True, stdout=subprocess.PIPE, stderr=subprocess.DEVNULL,
        ).stdout
    except (OSError, subprocess.CalledProcessError) as error:
        raise CaseError("same_head_snapshot_unavailable") from error
    require(head == revision, "same_head_revision_changed_after_replay")
    require(status == "", "same_head_worktree_dirty_after_replay")
    return reviewed


def validate_funded_public_report(report: dict[str, Any], revision: str, compiler: str,
                                  fresh_artifacts: dict[str, str],
                                  markers: dict[str, Any]) -> dict[str, Any]:
    """Recheck the retained allowlisted funded report and its canonical digest."""
    expected_top = {
        "schemaVersion", "compilerRevision", "genesis", "profile",
        "runtimeCodeHash", "metadataFingerprintSha256", "operations", "receipts",
        "canonicalReportSha256", "deployments",
    }
    require(isinstance(report, dict) and set(report) == expected_top,
            "funded_public_report_fields_mismatch")
    require(isinstance(report["schemaVersion"], int)
            and not isinstance(report["schemaVersion"], bool)
            and report["schemaVersion"] == 1,
            "funded_public_report_schema_version_mismatch")
    require(report["compilerRevision"] == revision,
            "funded_public_report_revision_mismatch")
    require(report["genesis"] == CHAIN["GENESIS"]
            and report["profile"] == "midnight-ledger-10-zkir-4.0.0-rc.2",
            "funded_public_report_chain_profile_mismatch")

    def checked_hash(value: Any, field: str) -> str:
        require(isinstance(value, str) and re.fullmatch(r"[0-9a-f]{64}", value) is not None,
                f"funded_public_report_hash_malformed:{field}")
        return value

    def checked_int(value: Any, field: str) -> int:
        require(isinstance(value, int) and not isinstance(value, bool) and value >= 0,
                f"funded_public_report_integer_malformed:{field}")
        return value

    checked_hash(report["runtimeCodeHash"], "runtimeCodeHash")
    checked_hash(report["metadataFingerprintSha256"], "metadataFingerprintSha256")
    canonical_digest = checked_hash(report["canonicalReportSha256"],
                                    "canonicalReportSha256")
    unsigned = {key: value for key, value in report.items()
                if key != "canonicalReportSha256"}
    canonical = json.dumps(unsigned, sort_keys=True, separators=(",", ":"),
                           ensure_ascii=False).encode("utf-8")
    require(digest(canonical) == canonical_digest,
            "funded_public_report_canonical_digest_mismatch")
    require(markers.get("canonicalReportSha256") == canonical_digest,
            "funded_public_marker_digest_mismatch")

    operation_fields = {
        "entrypoint", "compilerDigest", "manifestSha256", "circuitSha256",
        "impactSha256", "profileSha256", "verifierSha256", "k", "srsSha256",
    }
    operation_names = ("claimMint", "registerWithKey", "mint")
    degrees = (9, 13, 15)
    operations = report["operations"]
    require(isinstance(operations, list) and len(operations) == 3,
            "funded_public_report_operation_count_mismatch")
    for index, operation in enumerate(operations):
        require(isinstance(operation, dict) and set(operation) == operation_fields,
                f"funded_public_report_operation_fields_mismatch:{index}")
        require(operation["entrypoint"] == operation_names[index]
                and operation["compilerDigest"] == compiler
                and isinstance(operation["k"], int)
                and not isinstance(operation["k"], bool)
                and operation["k"] == degrees[index]
                and operation["profileSha256"] == LEDGER_10_PROFILE_SHA256,
                f"funded_public_report_operation_identity_mismatch:{index}")
        for field in ("manifestSha256", "circuitSha256", "impactSha256",
                      "profileSha256", "verifierSha256", "srsSha256"):
            checked_hash(operation[field], f"operation[{index}].{field}")
    mint = operations[2]
    require(mint["circuitSha256"] == fresh_artifacts[
                "OpenZeppelinPort.ConfidentialToken.mint.zkir"]
            and mint["impactSha256"] == fresh_artifacts[
                "OpenZeppelinPort.ConfidentialToken.mint.impact.json"]
            and mint["srsSha256"] ==
                "724c7c3d779148bb113c7ee9c034b2f27db16e6bdf315fde90105a9bad00b1de",
            "funded_public_report_mint_artifact_mismatch")

    receipt_order = ("deployToken", "deployCaller", "registerWithKey", "claimMintAndMint")
    expected_events = ("Deploy", "Deploy", "Call", "Call")
    receipt_fields = {
        "event", "chain", "inclusionHash", "inclusionHeight", "finalizedHash",
        "finalizedHeight", "extrinsicBlake2b256", "extrinsicIndex", "transactionId",
        "intentId", "contractAddress", "stateSha256", "secondaryStateSha256",
        "ledgerParametersSha256",
    }
    expected_chain = {
        "networkId": "undeployed",
        "genesis": report["genesis"],
        "profile": report["profile"],
        "specVersion": CHAIN["SPEC_VERSION"],
        "transactionVersion": 4,
    }
    receipts = report["receipts"]
    require(isinstance(receipts, dict) and set(receipts) == set(receipt_order),
            "funded_public_report_receipt_set_mismatch")
    heights: list[int] = []
    checked_receipts: dict[str, dict[str, Any]] = {}
    for name, event in zip(receipt_order, expected_events, strict=True):
        receipt = receipts[name]
        require(isinstance(receipt, dict) and set(receipt) == receipt_fields,
                f"funded_public_report_receipt_fields_mismatch:{name}")
        chain = receipt["chain"]
        require(receipt["event"] == event and isinstance(chain, dict)
                and set(chain) == set(expected_chain)
                and chain["networkId"] == expected_chain["networkId"]
                and chain["genesis"] == expected_chain["genesis"]
                and chain["profile"] == expected_chain["profile"],
                f"funded_public_report_receipt_identity_mismatch:{name}")
        require(checked_int(chain["specVersion"],
                            f"receipt.{name}.chain.specVersion")
                == expected_chain["specVersion"]
                and checked_int(chain["transactionVersion"],
                                f"receipt.{name}.chain.transactionVersion")
                == expected_chain["transactionVersion"],
                f"funded_public_report_receipt_chain_version_mismatch:{name}")
        for field in ("inclusionHash", "finalizedHash", "extrinsicBlake2b256",
                      "transactionId", "intentId", "contractAddress", "stateSha256",
                      "ledgerParametersSha256"):
            checked_hash(receipt[field], f"receipt.{name}.{field}")
        inclusion_height = checked_int(receipt["inclusionHeight"],
                                       f"receipt.{name}.inclusionHeight")
        finalized_height = checked_int(receipt["finalizedHeight"],
                                       f"receipt.{name}.finalizedHeight")
        checked_int(receipt["extrinsicIndex"], f"receipt.{name}.extrinsicIndex")
        require(finalized_height >= inclusion_height,
                f"funded_public_report_receipt_not_finalized:{name}")
        secondary = receipt["secondaryStateSha256"]
        require(isinstance(secondary, dict),
                f"funded_public_report_secondary_state_malformed:{name}")
        for address, state_hash in secondary.items():
            checked_hash(address, f"receipt.{name}.secondary.address")
            checked_hash(state_hash, f"receipt.{name}.secondary.hash")
        heights.append(inclusion_height)
        checked_receipts[name] = receipt

    require(heights == sorted(set(heights)),
            "funded_public_report_receipt_heights_not_ordered")
    for field in ("transactionId", "intentId", "extrinsicBlake2b256"):
        values = [checked_receipts[name][field] for name in receipt_order]
        require(len(values) == len(set(values)),
                f"funded_public_report_receipt_{field}_not_distinct")
    token = checked_receipts["deployToken"]["contractAddress"]
    caller = checked_receipts["deployCaller"]["contractAddress"]
    require(token != caller
            and checked_receipts["registerWithKey"]["contractAddress"] == token
            and checked_receipts["claimMintAndMint"]["contractAddress"] == caller,
            "funded_public_report_contract_link_mismatch")
    require(all(checked_receipts[name]["secondaryStateSha256"] == {}
                for name in receipt_order[:-1]),
            "funded_public_report_unexpected_secondary_state")
    mint_state = checked_receipts["claimMintAndMint"]["secondaryStateSha256"]
    require(len(mint_state) == 1 and token in mint_state,
            "funded_public_report_mint_state_not_linked_to_token")

    deployments = report["deployments"]
    require(isinstance(deployments, list) and len(deployments) == 2,
            "funded_public_report_deployment_count_mismatch")
    reviewed = (
        ("deployCaller", operations[0], "0d3f540f456585849c9f5869c78d9821a96444906c0b5269a05cfdc726f855cc"),
        ("deployToken", operations[2], "1554ffa150762a2cb616184a5f014af4cba965457776a7a1d0dc2ea834dee1a6"),
    )
    for slot, (name, operation, verifier) in enumerate(reviewed):
        entry = deployments[slot]
        require(isinstance(entry, dict) and type(entry.get("slot")) is int and entry == {
            "slot": slot,
            "contractAddress": checked_receipts[name]["contractAddress"],
            "entrypoint": operation["entrypoint"],
            "profileSha256": operation["profileSha256"],
            "verifierSha256": verifier,
            "intentId": checked_receipts["claimMintAndMint"]["intentId"],
            "stateSha256": checked_receipts[name]["stateSha256"],
        } and operation["verifierSha256"] == verifier,
                f"funded_public_report_deployment_mismatch:{slot}")

    summary = {
        "canonicalReportSha256": canonical_digest,
        "receiptCount": 4,
        "events": list(expected_events),
        "inclusionHeights": heights,
        "distinctTransactionIds": 4,
        "distinctIntentIds": 4,
        "distinctExtrinsicHashes": 4,
        "mintOperation": {
            "circuitSha256": mint["circuitSha256"],
            "impactSha256": mint["impactSha256"],
            "profileSha256": mint["profileSha256"],
            "k": mint["k"],
            "srsSha256": mint["srsSha256"],
        },
        "mintStateLinkedToToken": True,
    }
    require(markers == summary, "funded_public_report_summary_mismatch")
    return summary


def validate_full_replay_evidence(evidence: dict[str, Any], root: Path = ROOT
                                  ) -> dict[str, Any]:
    """Validate the launched runner's combined, same-HEAD proof and funded result."""
    expected_top = {
        "schemaVersion", "status", "revision", "runs", "fundedObserver",
        "freshArtifactSha256", "fundedPublicReport", "worktreeCleanAtEnd",
    }
    require(isinstance(evidence, dict) and set(evidence) == expected_top,
            "full_replay_evidence_fields_mismatch")
    runs = evidence["runs"]
    require(isinstance(runs, dict) and set(runs) == {
        "processorProof", "processorHistory", "freshArtifacts", "artifactChecker",
        "fundedObserver",
    }, "full_replay_run_set_mismatch")
    nonfunded_evidence = {
        "schemaVersion": evidence["schemaVersion"],
        "status": "pending_funded_observer",
        "revision": evidence["revision"],
        "runs": {key: runs[key] for key in (
            "processorProof", "processorHistory", "freshArtifacts", "artifactChecker")},
        "fundedObserver": {"status": "pending", "sameHeadResultSupplied": False},
        "freshArtifactSha256": evidence["freshArtifactSha256"],
        "worktreeCleanAtEnd": evidence["worktreeCleanAtEnd"],
    }
    validate_replay_evidence(nonfunded_evidence, root)
    require(evidence["status"] == "passed"
            and evidence["fundedObserver"] == {
                "status": "passed", "sameHeadResultSupplied": True,
            }, "full_replay_funded_observer_not_passed")
    funded_run = runs["fundedObserver"]
    require(isinstance(funded_run, dict)
            and set(funded_run) == {"exitCode", "stdoutMarkers"}
            and isinstance(funded_run.get("exitCode"), int)
            and not isinstance(funded_run.get("exitCode"), bool)
            and funded_run["exitCode"] == 0,
            "funded_observer_command_failed")
    markers = funded_run.get("stdoutMarkers")
    require(isinstance(markers, dict), "funded_observer_markers_missing")
    retained_public_report = evidence["fundedPublicReport"]
    validate_funded_public_report(retained_public_report, evidence["revision"],
                                  compiler_digest(root, evidence["revision"]),
                                  evidence["freshArtifactSha256"], markers)
    require(set(markers) == {
        "canonicalReportSha256", "receiptCount", "events", "inclusionHeights",
        "distinctTransactionIds", "distinctIntentIds", "distinctExtrinsicHashes",
        "mintOperation", "mintStateLinkedToToken",
    }, "funded_observer_marker_fields_mismatch")
    require(isinstance(markers["canonicalReportSha256"], str)
            and re.fullmatch(r"[0-9a-f]{64}", markers["canonicalReportSha256"]) is not None,
            "funded_observer_digest_malformed")
    require(isinstance(markers["receiptCount"], int)
            and not isinstance(markers["receiptCount"], bool)
            and markers["receiptCount"] == 4
            and markers["events"] == ["Deploy", "Deploy", "Call", "Call"],
            "funded_observer_receipt_summary_mismatch")
    heights = markers["inclusionHeights"]
    require(isinstance(heights, list) and len(heights) == 4
            and all(isinstance(height, int) and not isinstance(height, bool) and height >= 0
                    for height in heights)
            and heights == sorted(set(heights)),
            "funded_observer_receipt_heights_mismatch")
    require(all(isinstance(markers[name], int) and not isinstance(markers[name], bool)
                and markers[name] == 4 for name in (
                    "distinctTransactionIds", "distinctIntentIds",
                    "distinctExtrinsicHashes")),
            "funded_observer_receipt_identity_not_distinct")
    expected_mint = {
        "circuitSha256": ARTIFACT_SHA256[
            "OpenZeppelinPort.ConfidentialToken.mint.zkir"],
        "impactSha256": ARTIFACT_SHA256[
            "OpenZeppelinPort.ConfidentialToken.mint.impact.json"],
        "profileSha256": LEDGER_10_PROFILE_SHA256,
        "k": 15,
        "srsSha256": "724c7c3d779148bb113c7ee9c034b2f27db16e6bdf315fde90105a9bad00b1de",
    }
    require(isinstance(markers["mintOperation"], dict)
            and isinstance(markers["mintOperation"].get("k"), int)
            and not isinstance(markers["mintOperation"].get("k"), bool)
            and markers["mintOperation"] == expected_mint,
            "funded_observer_mint_artifact_link_mismatch")
    require(markers["mintStateLinkedToToken"] is True,
            "funded_observer_mint_state_link_missing")
    return {
        "status": "passed",
        "caseId": CASE_ID,
        "revision": evidence["revision"],
        "processorProofExitCode": runs["processorProof"]["exitCode"],
        "processorHistoryExitCode": runs["processorHistory"]["exitCode"],
        "artifactEmissionExitCode": runs["freshArtifacts"]["exitCode"],
        "artifactCheckerExitCode": runs["artifactChecker"]["exitCode"],
        "fundedObserverExitCode": funded_run["exitCode"],
        "canonicalReportSha256": markers["canonicalReportSha256"],
        "fundedPublicReport": retained_public_report,
        "receiptCount": markers["receiptCount"],
        "receiptEvents": markers["events"],
        "inclusionHeights": heights,
        "mintOperation": expected_mint,
        "rawReceiptsRetained": False,
        "rawHistoryPayloadsRetained": False,
    }


def child_runner_evidence(stdout: str) -> dict[str, Any]:
    lines = [line for line in stdout.splitlines() if line.strip()]
    require(len(lines) == 1 and lines[0].startswith("{"),
            "full_replay_child_output_missing_or_ambiguous")
    try:
        result = json.loads(lines[0], object_pairs_hook=unique_object)
    except (json.JSONDecodeError, CaseError) as error:
        raise CaseError("full_replay_child_json_invalid") from error
    require(isinstance(result, dict), "full_replay_child_output_not_object")
    require(lines[0] == json.dumps(result, sort_keys=True, separators=(",", ":"),
                                   ensure_ascii=False),
            "full_replay_child_json_not_canonical")
    return result


def child_runner_failure(stdout: str) -> dict[str, Any] | None:
    """Extract only fixed-code diagnostics from a failed runner child."""
    lines = [line for line in stdout.splitlines() if line.strip()]
    if len(lines) != 1 or not lines[0].startswith("{"):
        return None
    try:
        result = json.loads(lines[0], object_pairs_hook=unique_object)
    except (json.JSONDecodeError, CaseError):
        return None
    if not isinstance(result, dict) or lines[0] != json.dumps(
            result, sort_keys=True, separators=(",", ":"), ensure_ascii=False):
        return None
    if set(result) != {"status", "step", "reason", "exitCode"}:
        return None
    safe_steps = {
        "preflight", "repository_snapshot", "processorProof", "processorHistory",
        "freshArtifacts", "artifactChecker", "fundedObserver", "finalSnapshot",
    }
    reason = result["reason"]
    if (result["status"] != "rejected" or result["step"] not in safe_steps
            or not isinstance(reason, str)
            or re.fullmatch(r"[A-Za-z0-9_.:-]{1,160}", reason) is None):
        return None
    exit_code = result["exitCode"]
    if (exit_code is not None and
            (not isinstance(exit_code, int) or isinstance(exit_code, bool)
             or exit_code < 0)):
        return None
    return {"step": result["step"], "reason": reason, "exitCode": exit_code}


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--report", type=Path, default=REPORT)
    parser.add_argument("--artifacts", type=Path,
                        help="optional fresh compiler output directory for byte recheck")
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--same-head-replay", action="store_true",
                      help="run proof, four-history and fresh artifact checks on one clean HEAD")
    mode.add_argument("--full", action="store_true",
                      help="run all checks, including the live funded observer, on one clean HEAD")
    args = parser.parse_args(argv)
    try:
        case = load_report(args.report)
        result = validate_case(case, ROOT, args.artifacts)
        if args.full:
            if args.artifacts is not None:
                raise CaseError("full_replay_uses_its_own_fresh_artifacts")
            command = [sys.executable, "-B",
                       str(ROOT / "scripts/proofs/replay-confidential-token-mint-case.py"),
                       "--full"]
            child = subprocess.run(command, cwd=ROOT, text=True, capture_output=True,
                                   check=False)
            if child.returncode != 0:
                rejection = {"status": "rejected", "step": "full_replay_child",
                             "exitCode": child.returncode}
                child_error = child_runner_failure(child.stdout)
                if child_error is not None:
                    rejection["childStep"] = child_error["step"]
                    rejection["childReason"] = child_error["reason"]
                    if child_error["exitCode"] is not None:
                        rejection["failedCommandExitCode"] = child_error["exitCode"]
                print(json.dumps(rejection, sort_keys=True))
                return 1
            result = validate_full_replay_evidence(child_runner_evidence(child.stdout), ROOT)
        elif args.same_head_replay:
            runner = runpy.run_path(str(ROOT / "scripts/proofs/replay-confidential-token-mint-case.py"))
            evidence = runner["replay"](
                ROOT, MINT_CHECKER_PINS, ARTIFACT_SHA256, ARTIFACT_EXPECTED_REJECTIONS)
            result = validate_replay_evidence(evidence, ROOT)
    except (OSError, CaseError, KeyError, TypeError, ValueError) as error:
        print(json.dumps({"status": "rejected", "reason": str(error)}, sort_keys=True))
        return 1
    print(json.dumps(result, sort_keys=True))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
