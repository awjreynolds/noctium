"""Review the public development corpus without starting a node or loading a native library."""
from functools import partial
import hashlib
import json
from pathlib import Path
import re
import runpy

from installed.archive import validate_archive_pins
from replay_graph import LIVE_GRAPH_SDK
from replay_versions import validate_versions

ROOT = Path(__file__).resolve().parents[3]
PROOFS = ROOT / "scripts/proofs"
FINALITY = runpy.run_path(str(PROOFS / "check-sdk-scalar-finality.py"))
EDITION = runpy.run_path(str(PROOFS / "check-sdk-scalar-edition.py"))
READ_GUARD_BINDING = "df5c24ac06d2c8e2e577d5da2339a390e9d874c834e29f750b728b50c8f643c6"
BINDING_BY_EDITION = {
    EDITION["READ_GUARD_RECORD_PIN"]: READ_GUARD_BINDING,
    EDITION["UNIQUE_CONFIG_RECORD_PIN"]: READ_GUARD_BINDING,
    EDITION["CELL_REPLY_RECORD_PIN"]: "3bb5c24aa9f385b652dea9a3bf3f525243b6c704233721c8cc37beb2e65b726c",
    EDITION["TRANSACTION_HOST_RECORD_PIN"]: "7d45c1f44936ccc17af35a5ce07c16f595b14f5e230fe139b6e65fd12b75240d",
    EDITION["CALL_HOST_RECORD_PIN"]: "7d45c1f44936ccc17af35a5ce07c16f595b14f5e230fe139b6e65fd12b75240d",
    EDITION["FINALITY_RECORD_PIN"]: "7ef8666750b5b08bc37a98654954edb1cd823c39180da2023f23f4ca54aa1d44",
    EDITION["NAMED_RESULT_RECORD_PIN"]: "c9a53bdebb62e41b14781030a825fcd793a3309633ff7abb07bbc28f3c49f0a0",
}
PROTOCOLS = {"abiVersion": 1, "hostContextVersion": 1, "sdkVersion": 1, "witnessProtocolVersion": 2}
PACKED = {
    "nodeAdapter": "node/transaction.mjs", "nodeProofWorker": "node/proof-worker.mjs",
    "browserProofWorker": "web/proof-worker.mjs", "transactionCore": "typescript/dist/transaction.js",
    "nodeAddon": "node/noctium_node.node", "wasm": "web/noctium_witness_bg.wasm",
    "wasmLoader": "web/noctium_witness.js",
}
PUBLIC = {
    "archive", "application", "binding", "browserAdapter", "browserJournal", "browserProvider",
    "browserWorker", "clientDescriptor", "fixture", "nativeRuntime", "nodeContractRequest", "nodeWorker",
    "proofParameters", "receiptAuditor", "recovery", "scalarDevelopmentEdition", "sdkBoundaryReport",
    "web/app.js", "web/recover.js", "web/TypedWitness.ScalarWitness.claim.js", *PACKED,
}


def require(ok):
    if not ok:
        raise ValueError("invalid SDK audit corpus")


def digest(data):
    return hashlib.sha256(data).hexdigest()


BOOTSTRAP = {
    "browserBootstrap": "c4bbd073a0662b17117474558c02cae6927993bda20c01eec50a4d76ac9b7545",
    "browserController": "869982e6428194775547dfa34ab081a8c6a09576674af7202361675330f1c550",
}

AUDIT_ARCHIVE = "7671052d5a9376a0255b7137b74858b7cc951aba148514427adae4777f5cd951"
AUDIT_WORKERS = {
    "nodeWorker": "32b983384f0b8bdf998c1343692e25ecd545eaad4dee90876e25a519aa928247",
    "browserWorker": "82945a5fb9a774b00abb309169bd72fbcba29a069bb9e156ac9fc0521b3bb2b9",
}
DELAYED_WORKERS = {
    "nodeWorker": "3fcb133824b952b6892c577a372387552dfc025b94fb63c49b2f5235bbe99bbd",
    "browserWorker": "8582128bf9606c45afd8f963980f1600e84547ee5a5f256be22e98c52e963767",
}
PROGRESS_ARCHIVE = "b5d821ab40a19997e4337195e25aab432959ace33625c75dab3e3687043a5a61"
PROGRESS_WORKERS = {
    "nodeWorker": "3f5c8280f8eaf204ca90e98aec6f59debe79bab027197c405acdc39ebdf48eb8",
    "browserWorker": "19124b73f3b0e3cc351e27cb3fd7f78eff3b383346f7647b89fddbb4e9aa545a",
}


REPLAY_WORKERS = {
    "nodeWorker": "c3569bb44e747203ca651bb818c69403cf69561001e4b2e478b89f423d45c13a",
    "browserWorker": "392bf5808db3938959014b6eb22a7deb8c597fd8ce05355f391bd53dff183a62",
}


def verify_replay_workers(build):
    if any(build.get(name) != expected for name, expected in REPLAY_WORKERS.items()):
        raise ValueError("unexpected SDK replay worker")


# Pins for current replay. Retained records keep their original installed bytes.
REPLAY_BROWSER_ADAPTER = "cf39150c2fec386f1d2504da07e42c338a3c00664a11baed14ab64dca80cac9c"
REPLAY_NODE_ADAPTER = "c159beed8cdca102d10e45531c044d874f1c5b3142759f3a63ebc000c9cbc80b"


def verify_replay_node_adapter(build):
    if build.get("nodeAdapter") != REPLAY_NODE_ADAPTER:
        raise ValueError("unexpected SDK replay Node adapter")


def verify_replay_browser_adapter(path):
    with path.open("rb") as stream:
        pin = hashlib.file_digest(stream, "sha256").hexdigest()
    if pin != REPLAY_BROWSER_ADAPTER:
        raise ValueError("unexpected SDK replay browser adapter")
    return pin


def audit_fields(summary, *, bootstrap=False, current_edition=False, read_guard_edition=False):
    require(all(type(flag) is bool for flag in (bootstrap, current_edition, read_guard_edition))
            and not (current_edition and read_guard_edition))
    edition = ""
    if read_guard_edition:
        edition = "READ_GUARD_"
    elif not current_edition:
        edition = "PREVIOUS_"
    return _audit_fields(summary, bootstrap=bootstrap, edition=edition)


def live_fields(summary):
    # The installed Node adapter now owns witness request validation.
    fields = _audit_fields(summary, bootstrap=True, edition="CURRENT_", standalone_request=False, transaction_host=True)
    return fields | followup_fields(summary)


def followup_fields(summary):
    """Join each new Call to its original deployment and first Call."""
    groups = summary.get("followupReceipts")
    require(type(groups) is dict and set(groups) == {"normal", "dropped"})
    transactions, extrinsics, addresses = set(), set(), set()
    for scenario, hosts in groups.items():
        require(type(hosts) is dict and set(hosts) == {"node", "browser"})
        for name, receipt in hosts.items():
            pair = summary["publicReceipts"][scenario][name]
            triple = FINALITY["validate_continuation"]({**pair, "secondCall": receipt})
            FINALITY["after_start"](triple, summary["startHeads"][scenario][name])
            addresses.add(triple["deployment"]["contractAddress"])
            for row in triple.values():
                transactions.add(row["transactionId"])
                extrinsics.add(row["extrinsicHash"])
    require(len(addresses) == 4 and len(transactions) == len(extrinsics) == 12)
    return {"followupReceipts": groups}


def _audit_fields(summary, *, bootstrap, edition, standalone_request=True, transaction_host=False):
    heads, starts, receipts = summary["finalizedHeads"], summary["startHeads"], summary["publicReceipts"]
    FINALITY["validate_fresh_corpus"](receipts, heads, starts)
    versions = validate_versions(summary["toolVersions"])
    protocols = summary["protocolVersions"]
    require(protocols == PROTOCOLS and all(type(v) is int for v in protocols.values()))
    build = dict(summary["buildSha256"])
    files = validate_archive_pins(build.pop("installedFiles"), historical=not transaction_host)
    if bootstrap:
        for field, expected in BOOTSTRAP.items():
            require(build.pop(field, None) == expected)
    required = PUBLIC if standalone_request else PUBLIC - {"nodeContractRequest"}
    if transaction_host:
        required = required | {"transactionHost"}
        require(build.get("transactionHost") == files["typescript/dist/transaction-host.js"])
    extras = build.keys() - required
    # The live publication checker also requires the exact reviewed chunk names and bytes.
    require(required <= build.keys() and len(extras) == (2 if transaction_host else 1)
            and all(re.fullmatch(r"web/chunk-[A-Z0-9]{8}\.js", name) for name in extras))
    require(all(type(v) is str and re.fullmatch("[a-f0-9]{64}", v) for v in build.values()))
    require(all(build[k] == files[name] for k, name in PACKED.items()))
    if edition != "PREVIOUS_":
        # Native binaries vary by host. The reviewed TypeScript output is common.
        expected_binding = (LIVE_GRAPH_SDK["typescript/dist/binding.js"] if edition == "CURRENT_"
                            else BINDING_BY_EDITION.get(EDITION[edition + "RECORD_PIN"]))
        require(files["typescript/dist/binding.js"] == expected_binding)
    require(build["proofParameters"] == FINALITY["SRS"] and
            build["scalarDevelopmentEdition"] == EDITION[edition + "RECORD_PIN"] == digest(EDITION[edition + "RECORD"].read_bytes()) and
            build["sdkBoundaryReport"] == EDITION["BOUNDARY"]["REPORT"])
    return dict(publicReceipts=receipts, startHeads=starts, toolVersions=versions, protocolVersions=protocols)


def retained_fields(summary, *, delayed=False):
    """Archive-specific checks supplement the digest of the complete reviewed record."""
    fields = audit_fields(summary)
    build = summary["buildSha256"]
    require(build["receiptAuditor"] == "2eaf9a02df7b2bd5b4d695d443d460d07b163e7e0781aec4a007bc69451f192a")
    require(build["archive"] == AUDIT_ARCHIVE)
    workers = DELAYED_WORKERS if delayed else AUDIT_WORKERS
    require(all(build.get(name) == expected for name, expected in workers.items()))
    require(build["browserAdapter"] == "18b87993b412f2c61c4d7d18b91f1ef31e617e861c4eecd8c41962b6fc2d2b4f")
    require(build["nodeContractRequest"] == "682fee3f78a596a4a1641032f0552fe3a9af66a783e5d0faf4f9645961609e36")
    if delayed:
        supplement = "26c228792b82233b6cb79d7b4ca5fd8e3eda749a78a5f738c7fc1f85d2428a40"
        require(summary.get("sdkSupplementSha256") == supplement)
        require(summary.get("staleJournalRevisionRejectedOnBothHosts") is True)
        fields.update(sdkSupplementSha256=supplement, staleJournalRevisionRejectedOnBothHosts=True)
    else:
        require("sdkSupplementSha256" not in summary and "staleJournalRevisionRejectedOnBothHosts" not in summary)
    encoded = json.dumps(build["installedFiles"], sort_keys=True, separators=(",", ":")).encode()
    require(digest(encoded) == "ab24c51d660d94fc0572ee5513b7eec316dace13bb90c7be417b49b217ea03af")
    return fields


def progress_fields(summary, *, bootstrap=False):
    """Pin the independently rebuilt package, bundled adapter and interruption probes."""
    return _progress(summary, bootstrap, PROGRESS_ARCHIVE,
                     "b7c20cd1e3ee4e4f00cdad22590fd3d1e1480de5002b4387e0da3857665cd970",
                     "dab82e43bafc323be9a9390f340c4bcf502b7c482d4eee5a3f34b5cc81350f81" if bootstrap else
                     "91ddd2aabeb05b1db9d1210aafad406e7c3d5e6b5ef262761957f8f09e4f0e03")


READ_ARCHIVE = "e11222f8fed18765ac6ebad5377b46077773c46de22702670aa8b90ce46d46f6"
JOURNAL_REJECTION_ARCHIVE = "2f37e1396556436db1615de6d2629be5f70bf58c98abbf5699ef4f25e636c212"
READ_GUARD_SUPPLEMENT = "ba349fd77d0a2878e43f63b28d69ac387a9eb5b5a160e9695c8a1a7786096398"
PROGRESS_BROWSER_ADAPTER = "344ab7c65ea45e5ff5b095b2e20301b0175b06ad81d7834fe4c35bc254beb1b7"

# Keep this retained worker pair independent of the workers for a new live replay.
JOURNAL_REJECTION_WORKERS = {
    "nodeWorker": "3f5c8280f8eaf204ca90e98aec6f59debe79bab027197c405acdc39ebdf48eb8",
    "browserWorker": "edb5bf6a7e78eb7160d22d9808ea884040a6b739e69f216ac0ae0922b39f84fb",
}
TERMINAL_LOSS_WORKERS = {
    "nodeWorker": "a3c950bdb6d73b0582949fbfebb5536270f4be186e97b9725d8e34109566489e",
    "browserWorker": "87ee693b8ad0fb6f75692ca64ac2fc2cd92d1a95fbc3494ed5f93a872ef2a894"
}
# The crossed-acknowledgement replay is a separate retained worker pair.
TERMINAL_CROSSED_WORKERS = {
    "nodeWorker": "a3c950bdb6d73b0582949fbfebb5536270f4be186e97b9725d8e34109566489e",
    "browserWorker": "eb3e3fb91be8d7f5028bb635c05da9062c177d3aa742f1a02335eac590c562cf",
}
# The Node crossed replay follows the browser crossed replay and retains its own pair.
TERMINAL_NODE_CROSSED_WORKERS = {
    "nodeWorker": "4f89c1b53442ade4d5da909e3bb22e7789a2fb01147ab2a35d20f3904e3ef9ca",
    "browserWorker": "eb3e3fb91be8d7f5028bb635c05da9062c177d3aa742f1a02335eac590c562cf",
}
# Keep assertion coverage pinned independently of the build's current workers.
STAGED_REFUSAL_WORKERS = {
    "nodeWorker": "517ab38de0b37a433a99496d51c4274cc1d5c460e7ae03f08f53dd89768609b9",
    "browserWorker": "0b1022476708d2db1c4e2288122086d31bde80f802a69e8c6131036fe90e949e",
}
RETAINED_TARGET_WORKERS = {
    "nodeWorker": "a642a4bbe4d8803f6a38ccaa96def773537bdff4a1e9d08f85573c9f4594d58b",
    "browserWorker": "95e3d111943b224ee2c816897e3bf4560b236feaacb913271ee2b0970fa80a07",
}
TRANSACTION_HOST_WORKERS = {
    "nodeWorker": "c3569bb44e747203ca651bb818c69403cf69561001e4b2e478b89f423d45c13a",
    "browserWorker": "392bf5808db3938959014b6eb22a7deb8c597fd8ce05355f391bd53dff183a62",
}
TERMINAL_LOSS_CLAIM = "lostTerminalPersistAcknowledgementRecoveredOnBothHosts"


def verify_terminal_workers(pins):
    """Check the terminal retry assertions before starting any ledger."""
    verify_replay_workers(pins)
    if any(pins.get(key) != value for key, value in TRANSACTION_HOST_WORKERS.items()):
        raise ValueError("unreviewed SDK terminal recovery workers")


def live_scenario(raw, node, browser, drop, pins):
    """Project only controls checked by both workers for this scenario."""
    from replay_evidence import evidence

    verify_terminal_workers(pins)
    result = evidence(raw, node, browser, drop)
    if drop:
        keys = ("lostInitialPersistAcknowledgementRecovered", "lostPrivateCommitAcknowledgementRecovered",
                "staleJournalRevisionRejected", "stalePrivateRevisionRejected")
    else:
        keys = ("stagedWitnessRefused", "stagedWitnessCancelled", "crossedApprovalsRefused",
                "preparedCancellationDurable", "preparedProgressInterrupted", "committedProgressInterrupted")
    claims = {key + "OnBothHosts": node[key] is True and browser[key] is True
              for key in (*keys, "recoveredTargetReused", "followupCommitted")}
    require(all(claims.values()))
    if drop:
        # Only these reviewed workers complete the dropped path after the
        # terminal retry and unchanged-journal checks. A new worker pin alone
        # must never inherit this claim from the private CAS retry flag.
        claims[TERMINAL_LOSS_CLAIM] = True
    return result, claims


# Keep the new archive separate from the earlier run with identical worker scripts.
RECOVERY_DISPATCH_ARCHIVE = "0b40c0af84a5a74e66e52fdcf410e0eccb33833c44738876b4c36d41d1acd097"
RECOVERY_DISPATCH_BUILD = "4090b53f0c9ea2cf317b39ff4fe2876579cdcb98748cdb9ec1e3fdadc250fbc7"
WALLET_CANCEL_ARCHIVE = "b8f891af8cf8a01353afc593f405b3bd9c500be2541de1eee840c471755fc162"
WALLET_CANCEL_BUILD = "b488637f8a364399c330a7a3c56a3d944b11c094367e5f61ba9d0c8a80a5d11e"
CELL_REPLY_ARCHIVE = "dc5cb56db6d689ac828fc8439c10b58a008442abfa3b507353e4767413baf56b"
CELL_REPLY_BUILD = "a8acc974f0923e657c6187c3f829280536f2cefd0559c7b17692815f0959b674"
UNIQUE_CONFIG_ARCHIVE = "f5f9e5c3cdc42764b55906515986fc1ba8960d102d0b8bc0a339ed765decc14a"
UNIQUE_CONFIG_BUILD = "bcb8b01f00981e3741a483487868f15c38766edfa62768f456f87ed6d85471dc"
UNIQUE_CONFIG_SUPPLEMENT = "ba349fd77d0a2878e43f63b28d69ac387a9eb5b5a160e9695c8a1a7786096398"
STAGED_REFUSAL_NAME = "staged-refusal"
STAGED_REFUSAL_CLAIM = "stagedWitnessRefusedOnBothHosts"
STAGED_REFUSAL_APPLICATION = "942347e8a564d36ab0962c32e80abc84692b59ba44f66e6b8384c3f64a8e85a2"
STAGED_REFUSAL_BUILD = "5b98064615a5b0a8448eaac610524b9178081c2f76f6de1f63368af8d8a062d8"

RETAINED_TARGET_NAME = "retained-target"
RETAINED_TARGET_APPLICATION = "942347e8a564d36ab0962c32e80abc84692b59ba44f66e6b8384c3f64a8e85a2"
HISTORICAL_RECOVERY_PIN = "302a4d24d6db435c04f1cd021ae3841964ab57ea8b7095770fb4e8c11b5b7cbd"
RETAINED_TARGET_ARCHIVE = "a68fa94afdd64439f85eaf47c91cc96825513059646d6886eb564a881d639d11"
RETAINED_TARGET_BUILD = "b51966ab927da47e136b5981b80eeaed964de8d8919cdcf6ae74ad23e80f324e"

TRANSACTION_HOST_NAME = "transaction-host"
TRANSACTION_HOST_APPLICATION = "3a363ed01da8bdb05a4b550dee002c3b3c3774d023d630c497bafd750c605ae8"
TRANSACTION_HOST_RECOVERY = "d25ffb5e46ae632a0bcf01a8f7a0159589c698e2a0f825d9a403f14195d3f070"
TRANSACTION_HOST_ARCHIVE = "f39498ba316b4e5a9c15b82a3bcef7013e4836fb4903e4e33352cf0761078541"
TRANSACTION_HOST_BUILD = "37e4c72b0253c2febbb5d68a17ea6bd4a2e3a99059be2383996fd388a0746a0c"
TRANSACTION_HOST_SUPPLEMENT = "ba349fd77d0a2878e43f63b28d69ac387a9eb5b5a160e9695c8a1a7786096398"
RETAINED_TRANSACTION_HOST_WORKERS = {
    "nodeWorker": "4718bac25a2606c2e813ecb571c04259555ce4db4a9c945021a06179540c16e3",
    "browserWorker": "7bc4e5163f5807d1611e1fdf1d9029f210ec83bbcf2ab1a005ff25154ca58aab",
}

TARGET_REUSE_NAME = "target-reuse"
TARGET_REUSE_APPLICATION = "3a363ed01da8bdb05a4b550dee002c3b3c3774d023d630c497bafd750c605ae8"
TARGET_REUSE_RECOVERY = "d25ffb5e46ae632a0bcf01a8f7a0159589c698e2a0f825d9a403f14195d3f070"
TARGET_REUSE_ARCHIVE = "f35e5b1d0dbc17c8e5c06427c540fd31a8f75a414908f5f4652b66fe635ebb73"
TARGET_REUSE_BUILD = "889ca1ae1d71897a743359a6299bf13dab082364e5f8ef9bbd2e21d427ad77ba"
TARGET_REUSE_SUPPLEMENT = "ba349fd77d0a2878e43f63b28d69ac387a9eb5b5a160e9695c8a1a7786096398"
RETAINED_TARGET_REUSE_WORKERS = {
    "nodeWorker": "597f4c6c82b44c96b126e869dc67f9ab15cefbe4a9eecec1ef1069fcb2158cf1",
    "browserWorker": "ee28d3ae9e65af3f488e3d79cb889de7ebc1e2227ed76880262b56e8389f0992",
}

FOLLOWUP_NAME = "followup"
FOLLOWUP_APPLICATION = "2c029fe94f705546c05be4089c7001fec47adc3c6921800b1d367bb76f86fe0a"
FOLLOWUP_RECOVERY = "d25ffb5e46ae632a0bcf01a8f7a0159589c698e2a0f825d9a403f14195d3f070"
FOLLOWUP_ARCHIVE = "f35e5b1d0dbc17c8e5c06427c540fd31a8f75a414908f5f4652b66fe635ebb73"
FOLLOWUP_BUILD = "4fab247c7453d611196c2feced6ac6376b99cd4b0df3af98fd0670c004536fad"
FOLLOWUP_SUPPLEMENT = "ba349fd77d0a2878e43f63b28d69ac387a9eb5b5a160e9695c8a1a7786096398"
RETAINED_FOLLOWUP_WORKERS = {
    "nodeWorker": "9ca6e19467e01e230367fe3cc13cd9540d3e60f82ea5441246eace4dcd3bbaf6",
    "browserWorker": "c58306dde0a184a5fc47747e0590dbcf42660e55692a51a5b1b1e00f86fdc99b",
}

CALL_HOST_NAME = "call-host"
CALL_HOST_APPLICATION = "2b7c472663d6b1db3ea6e3b9b87990af507bc7101e76e2514d8013e7a6f043cd"
CALL_HOST_RECOVERY = "d25ffb5e46ae632a0bcf01a8f7a0159589c698e2a0f825d9a403f14195d3f070"
CALL_HOST_ARCHIVE = "59bec40b20acba50103e498170f81ffef2592ea1bc0c6cb7376749af4544d9a4"
CALL_HOST_BUILD = "d9dbe868c3bcea5d1a9c40fd4c794387795a5785e2559597c2e954dce5eb4351"
CALL_HOST_SUPPLEMENT = "ba349fd77d0a2878e43f63b28d69ac387a9eb5b5a160e9695c8a1a7786096398"
RETAINED_CALL_HOST_WORKERS = {
    "nodeWorker": "59220d2dd4ec819d5a437e07937946a58988c04dae06d8e54147681653afd5c8",
    "browserWorker": "add7a9aca42c13809e4d60047d49e57fc7a90a4eeb3b6f525d3eadcb9cf6537b",
}

INTERRUPTED_NAME = "interrupted"
INTERRUPTED_APPLICATION = "1d024b502d28df776c950c71b09b877b082af8b3eeddfbef5f854ca877e889a7"
INTERRUPTED_RECOVERY = "d25ffb5e46ae632a0bcf01a8f7a0159589c698e2a0f825d9a403f14195d3f070"
INTERRUPTED_BUILD = "f9c1df43945c5396fb87aca7e6e8914e5128b4ef53d621fe9c5d4da4daf35b6f"
INTERRUPTED_SUPPLEMENT = "ba349fd77d0a2878e43f63b28d69ac387a9eb5b5a160e9695c8a1a7786096398"
RETAINED_INTERRUPTED_WORKERS = {
    "nodeWorker": "0663c62800d2e50235f0135c73471097f24654eea1f6ffb4821efe1d201b6a46",
    "browserWorker": "392bf5808db3938959014b6eb22a7deb8c597fd8ce05355f391bd53dff183a62",
}

PROCESS_NAME = "process"
PROCESS_BUILD = "59939b46827e5c1fad36538325cf87330db5c8901de9ac1628385b46b186b4b7"
RETAINED_PROCESS_WORKERS = {
    **RETAINED_INTERRUPTED_WORKERS,
    "nodeWorker": "f211b657d4ddeb64267dceefcd591ba22188bd5e90a2666449ae4985a1ef1e37",
}

CRASH_NAME = "crash"
CRASH_CLAIM = "nodeTerminatedAfterAcceptance"
CRASH_APPLICATION = "1d024b502d28df776c950c71b09b877b082af8b3eeddfbef5f854ca877e889a7"
CRASH_RECOVERY = "d25ffb5e46ae632a0bcf01a8f7a0159589c698e2a0f825d9a403f14195d3f070"
CRASH_ARCHIVE = "59bec40b20acba50103e498170f81ffef2592ea1bc0c6cb7376749af4544d9a4"
CRASH_BUILD = "d1750f30f99e9ddf23b8e477f622777b04a1ada7523ccc9ae14b8c8e0b5c3f84"
CRASH_SUPPLEMENT = "ba349fd77d0a2878e43f63b28d69ac387a9eb5b5a160e9695c8a1a7786096398"
RETAINED_CRASH_WORKERS = {
    "nodeWorker": "c3569bb44e747203ca651bb818c69403cf69561001e4b2e478b89f423d45c13a",
    "browserWorker": "392bf5808db3938959014b6eb22a7deb8c597fd8ce05355f391bd53dff183a62",
}

NAMED_CRASH_NAME = "named-crash"
NAMED_CRASH_ARCHIVE = "3574cc3dec0772e452a492d4a29fe028deedc9123f0defd931359b6f6409a2aa"
NAMED_CRASH_BUILD = "21cff9e668c72002ad18875752eb4dd2783195ef29a0d64f8819f8264d63d7d0"

PROCESSOR_CRASH_NAME = "processor-crash"
PROCESSOR_CRASH_APPLICATION = CRASH_APPLICATION
PROCESSOR_CRASH_RECOVERY = CRASH_RECOVERY
PROCESSOR_CRASH_ARCHIVE = "c72f6c5f763c599cdad79c5c8ddc45b2db626000c7ef56deecf5de04ef9ce39c"
PROCESSOR_CRASH_BUILD = "b9e894f110e754909b071eac25fc7a94023dfb043f4159d712b6ab065a20da07"

MAP_CRASH_NAME = "map-crash"
MAP_CRASH_APPLICATION = CRASH_APPLICATION
MAP_CRASH_RECOVERY = CRASH_RECOVERY
MAP_CRASH_ARCHIVE = "e657a1ebaf65b815e059729a5c2906b91b7f94564b49cbf1f5ba6c1a01fe168e"
MAP_CRASH_BUILD = "18016fdfb359b8b1c663a2be587df490dc19a670043922879078685b07e7b89b"

UNIQUE_CONFIG_WORKERS = {
    "nodeWorker": "4f89c1b53442ade4d5da909e3bb22e7789a2fb01147ab2a35d20f3904e3ef9ca",
    "browserWorker": "eb3e3fb91be8d7f5028bb635c05da9062c177d3aa742f1a02335eac590c562cf",
}


def _configuration_fields(summary, *, edition, archive, build_pin, workers=UNIQUE_CONFIG_WORKERS,
                          standalone_request=True):
    fields = _audit_fields(summary, bootstrap=True, edition=edition, standalone_request=standalone_request)
    build = summary["buildSha256"]
    require(build["archive"] == archive)
    require(all(build[name] == expected for name, expected in workers.items()))
    # Include host executables and generated web bundles alongside the installed files.
    encoded = json.dumps(build, sort_keys=True, separators=(",", ":")).encode()
    require(digest(encoded) == build_pin)
    require(summary.get("sdkSupplementSha256") == UNIQUE_CONFIG_SUPPLEMENT)
    fields["sdkSupplementSha256"] = UNIQUE_CONFIG_SUPPLEMENT
    for flag in (
        "crossedApprovalsRefusedOnBothHosts", "preparedCancellationDurableOnBothHosts",
        "preparedProgressInterruptedOnBothHosts", "committedProgressInterruptedOnBothHosts",
        "lostInitialPersistAcknowledgementRecoveredOnBothHosts",
        "lostPrivateCommitAcknowledgementRecoveredOnBothHosts", TERMINAL_LOSS_CLAIM,
        "staleJournalRevisionRejectedOnBothHosts", "stalePrivateRevisionRejectedOnBothHosts",
    ):
        require(summary.get(flag) is True)
        fields[flag] = True
    return fields


def staged_refusal_fields(summary):
    """Require the refusal claim from the independently reviewed worker pair."""
    require(summary.get(STAGED_REFUSAL_CLAIM) is True)
    require(summary["buildSha256"]["application"] == STAGED_REFUSAL_APPLICATION)
    fields = _configuration_fields(summary, edition="CELL_REPLY_", archive=RECOVERY_DISPATCH_ARCHIVE,
                                   build_pin=STAGED_REFUSAL_BUILD, workers=STAGED_REFUSAL_WORKERS)
    fields[STAGED_REFUSAL_CLAIM] = True
    return fields


def retained_target_fields(summary):
    """Require the refusal recorded by the retained proving target."""
    require(summary.get(STAGED_REFUSAL_CLAIM) is True)
    build = summary["buildSha256"]
    require(build["application"] == RETAINED_TARGET_APPLICATION and build["recovery"] == HISTORICAL_RECOVERY_PIN)
    fields = _configuration_fields(summary, edition="CELL_REPLY_", archive=RETAINED_TARGET_ARCHIVE,
                                   build_pin=RETAINED_TARGET_BUILD, workers=RETAINED_TARGET_WORKERS,
                                   standalone_request=False)
    fields[STAGED_REFUSAL_CLAIM] = True
    return fields


def transaction_host_fields(summary):
    """Validate the reviewed transaction-host archive and observed replay controls."""
    return _transaction_host_fields(
        summary, archive=TRANSACTION_HOST_ARCHIVE, application=TRANSACTION_HOST_APPLICATION,
        recovery=TRANSACTION_HOST_RECOVERY, workers=RETAINED_TRANSACTION_HOST_WORKERS,
        build_pin=TRANSACTION_HOST_BUILD, supplement=TRANSACTION_HOST_SUPPLEMENT,
    )


def target_reuse_fields(summary):
    """Validate the reviewed build and the observed reuse of recovered targets."""
    fields = _transaction_host_fields(
        summary, archive=TARGET_REUSE_ARCHIVE, application=TARGET_REUSE_APPLICATION,
        recovery=TARGET_REUSE_RECOVERY, workers=RETAINED_TARGET_REUSE_WORKERS,
        build_pin=TARGET_REUSE_BUILD, supplement=TARGET_REUSE_SUPPLEMENT,
    )
    require(summary.get("recoveredTargetReusedOnBothHosts") is True)
    fields["recoveredTargetReusedOnBothHosts"] = True
    return fields


def retained_followup_fields(summary):
    """Validate the reviewed build and the second call receipts."""
    return _retained_two_call_fields(
        summary, archive=FOLLOWUP_ARCHIVE, application=FOLLOWUP_APPLICATION,
        recovery=FOLLOWUP_RECOVERY, workers=RETAINED_FOLLOWUP_WORKERS,
        build_pin=FOLLOWUP_BUILD, supplement=FOLLOWUP_SUPPLEMENT,
    )


def retained_call_host_fields(summary):
    """Validate the call-host edition and its second call receipts."""
    return _retained_two_call_fields(
        summary, archive=CALL_HOST_ARCHIVE, application=CALL_HOST_APPLICATION,
        recovery=CALL_HOST_RECOVERY, workers=RETAINED_CALL_HOST_WORKERS,
        build_pin=CALL_HOST_BUILD, supplement=CALL_HOST_SUPPLEMENT, edition="CALL_HOST_",
    )


def retained_interrupted_fields(summary):
    """Pin the interrupted workers independently of the earlier run on this archive."""
    return _retained_two_call_fields(
        summary, archive=CALL_HOST_ARCHIVE, application=INTERRUPTED_APPLICATION,
        recovery=INTERRUPTED_RECOVERY, workers=RETAINED_INTERRUPTED_WORKERS,
        build_pin=INTERRUPTED_BUILD, supplement=INTERRUPTED_SUPPLEMENT, edition="CALL_HOST_",
    )


def retained_process_fields(summary):
    """Validate the separate Node process replay on the interrupted edition."""
    return _retained_two_call_fields(
        summary, archive=CALL_HOST_ARCHIVE, application=INTERRUPTED_APPLICATION,
        recovery=INTERRUPTED_RECOVERY, workers=RETAINED_PROCESS_WORKERS,
        build_pin=PROCESS_BUILD, supplement=INTERRUPTED_SUPPLEMENT, edition="CALL_HOST_",
    )


def retained_crash_fields(summary):
    """Validate the ledger run with Node termination after accepted submission."""
    return _retained_crash_fields(
        summary, archive=CRASH_ARCHIVE, application=CRASH_APPLICATION,
        recovery=CRASH_RECOVERY, workers=RETAINED_CRASH_WORKERS,
        build_pin=CRASH_BUILD, supplement=CRASH_SUPPLEMENT, edition="CALL_HOST_",
    )


def retained_named_crash_fields(summary):
    """Check the termination replay on the SDK with named results."""
    return _retained_crash_fields(
        summary, archive=NAMED_CRASH_ARCHIVE, application=CRASH_APPLICATION,
        recovery=CRASH_RECOVERY, workers=RETAINED_CRASH_WORKERS,
        build_pin=NAMED_CRASH_BUILD, supplement=CRASH_SUPPLEMENT, edition="NAMED_RESULT_",
    )


def retained_processor_crash_fields(summary):
    """Validate the Node termination run on the processor replay build."""
    return _retained_crash_fields(
        summary, archive=PROCESSOR_CRASH_ARCHIVE, application=PROCESSOR_CRASH_APPLICATION,
        recovery=PROCESSOR_CRASH_RECOVERY, workers=RETAINED_CRASH_WORKERS,
        build_pin=PROCESSOR_CRASH_BUILD, supplement=CRASH_SUPPLEMENT, edition="FINALITY_",
    )


def retained_map_crash_fields(summary):
    """Validate the separately retained Node termination run on the map edition."""
    return _retained_crash_fields(
        summary, archive=MAP_CRASH_ARCHIVE, application=MAP_CRASH_APPLICATION,
        recovery=MAP_CRASH_RECOVERY, workers=RETAINED_CRASH_WORKERS,
        build_pin=MAP_CRASH_BUILD, supplement=CRASH_SUPPLEMENT, edition="FINALITY_",
    )


def _retained_crash_fields(summary, **pins):
    require(summary.get(CRASH_CLAIM) is True)
    fields = _retained_two_call_fields(summary, **pins)
    fields[CRASH_CLAIM] = True
    return fields


def _retained_two_call_fields(summary, **pins):
    fields = _transaction_host_fields(summary, **pins)
    for claim in ("recoveredTargetReusedOnBothHosts", "followupCommittedOnBothHosts"):
        require(summary.get(claim) is True)
        fields[claim] = True
    return dict(fields, **followup_fields(summary))


def receipt_chains(fields):
    """Enumerate audited receipts by deployment for inventory and native comparison."""
    followups = fields.get("followupReceipts")
    for mode, hosts in fields["publicReceipts"].items():
        for host, pair in hosts.items():
            yield pair if followups is None else dict(pair, secondCall=followups[mode][host])


def _transaction_host_fields(summary, *, archive, application, recovery, workers, build_pin, supplement,
                             edition="TRANSACTION_HOST_"):
    fields = _audit_fields(summary, bootstrap=True, edition=edition, standalone_request=False,
                           transaction_host=True)
    build = summary["buildSha256"]
    require(build["archive"] == archive and build["application"] == application and build["recovery"] == recovery
            and all(build[name] == expected for name, expected in workers.items()))
    encoded = json.dumps(build, sort_keys=True, separators=(",", ":")).encode()
    require(digest(encoded) == build_pin)
    require(summary.get("sdkSupplementSha256") == supplement)
    fields["sdkSupplementSha256"] = supplement
    for flag in (
        "crossedApprovalsRefusedOnBothHosts",
        "preparedCancellationDurableOnBothHosts",
        "preparedProgressInterruptedOnBothHosts",
        "committedProgressInterruptedOnBothHosts",
        "lostInitialPersistAcknowledgementRecoveredOnBothHosts",
        "lostPrivateCommitAcknowledgementRecoveredOnBothHosts",
        "lostTerminalPersistAcknowledgementRecoveredOnBothHosts",
        "staleJournalRevisionRejectedOnBothHosts",
        "stalePrivateRevisionRejectedOnBothHosts",
        "stagedWitnessRefusedOnBothHosts",
        "stagedWitnessCancelledOnBothHosts",
    ):
        require(summary.get(flag) is True)
        fields[flag] = True
    return fields


def read_guard_fields(summary):
    """The read revocation build used a new binding and 110 supplemental statements."""
    return _progress(summary, True, READ_ARCHIVE,
                     "03e5a7d8bcac8e76a3b5d72a401c8dfd9b88c220b9088ee542825ea7c2b3a0b7",
                     READ_GUARD_SUPPLEMENT, read_guard_edition=True)


def journal_rejection_fields(summary):
    """Bind the journal rejection replay to its installed package and workers."""
    require(TERMINAL_LOSS_CLAIM not in summary)
    return _journal_recovery_fields(summary, JOURNAL_REJECTION_WORKERS)


def terminal_loss_fields(summary):
    """Bind terminal persistence acknowledgement recovery to its own workers."""
    return _terminal_recovery_fields(summary, TERMINAL_LOSS_WORKERS)


def terminal_crossed_fields(summary):
    """Keep the crossed acknowledgement worker identity separate from terminal loss."""
    return _terminal_recovery_fields(summary, TERMINAL_CROSSED_WORKERS)


def _terminal_recovery_fields(summary, workers):
    require(summary.get(TERMINAL_LOSS_CLAIM) is True)
    fields = _journal_recovery_fields(summary, workers)
    fields[TERMINAL_LOSS_CLAIM] = True
    return fields


def _journal_recovery_fields(summary, workers):
    build = summary["buildSha256"]
    require(build.get("clientDescriptor") == "a32ed6eddda9926fcfde806d11f5e80b0f374c323c87a39fa81be2205659d6bd"
            and build.get("fixture") == "54382ee2ab36762a530c165f54ae9c5251b388566eb832ce58235fbc2dee426d")
    return _progress(
        summary, True, JOURNAL_REJECTION_ARCHIVE,
        "b99d57c02788234b2bcfddf95abf5f39202d60e73527a4dc295f5f7ec4695d84",
        READ_GUARD_SUPPLEMENT, read_guard_edition=True,
        browser_adapter="b4471fe0655a10a6f88666a153a56c5d96a98af2163044fcc4791edf1b7fe79f",
        workers=workers,
    )


def _progress(summary, bootstrap, archive, inventory, supplement, *, read_guard_edition=False,
              browser_adapter=PROGRESS_BROWSER_ADAPTER, workers=PROGRESS_WORKERS):
    fields = audit_fields(summary, bootstrap=bootstrap, read_guard_edition=read_guard_edition)
    build = summary["buildSha256"]
    pins = {
        "archive": archive,
        "transactionCore": "eee3411a09e64f6fb06b1d24d2c8a77eb6f133baf83c9748d2186f276d907a18",
        "browserAdapter": browser_adapter,
        "nodeContractRequest": "682fee3f78a596a4a1641032f0552fe3a9af66a783e5d0faf4f9645961609e36",
        "receiptAuditor": "2eaf9a02df7b2bd5b4d695d443d460d07b163e7e0781aec4a007bc69451f192a",
    }
    require(all(build[name] == value for name, value in pins.items()))
    require(all(build.get(name) == expected for name, expected in workers.items()))
    encoded = json.dumps(build["installedFiles"], sort_keys=True, separators=(",", ":")).encode()
    require(digest(encoded) == inventory)
    require(summary.get("sdkSupplementSha256") == supplement)
    fields["sdkSupplementSha256"] = supplement
    for flag in ("preparedProgressInterruptedOnBothHosts", "committedProgressInterruptedOnBothHosts",
                 "staleJournalRevisionRejectedOnBothHosts"):
        require(summary.get(flag) is True)
        fields[flag] = True
    return fields


def _retained_build(archive, workers, bootstrap=False):
    return archive, workers.get("nodeWorker"), workers.get("browserWorker"), bootstrap


RETAINED_SCENARIOS = {
    _retained_build(NAMED_CRASH_ARCHIVE, RETAINED_CRASH_WORKERS, True):
        (NAMED_CRASH_NAME, retained_named_crash_fields),
    _retained_build(PROCESSOR_CRASH_ARCHIVE, RETAINED_CRASH_WORKERS, True):
        (PROCESSOR_CRASH_NAME, retained_processor_crash_fields),
    _retained_build(MAP_CRASH_ARCHIVE, RETAINED_CRASH_WORKERS, True):
        (MAP_CRASH_NAME, retained_map_crash_fields),
    _retained_build(CRASH_ARCHIVE, RETAINED_CRASH_WORKERS, True):
        (CRASH_NAME, retained_crash_fields),
    _retained_build(CALL_HOST_ARCHIVE, RETAINED_PROCESS_WORKERS, True):
        (PROCESS_NAME, retained_process_fields),
    _retained_build(CALL_HOST_ARCHIVE, RETAINED_INTERRUPTED_WORKERS, True):
        (INTERRUPTED_NAME, retained_interrupted_fields),
    _retained_build(CALL_HOST_ARCHIVE, RETAINED_CALL_HOST_WORKERS, True):
        (CALL_HOST_NAME, retained_call_host_fields),
    _retained_build(FOLLOWUP_ARCHIVE, RETAINED_FOLLOWUP_WORKERS, True):
        (FOLLOWUP_NAME, retained_followup_fields),
    _retained_build(TARGET_REUSE_ARCHIVE, RETAINED_TARGET_REUSE_WORKERS, True):
        (TARGET_REUSE_NAME, target_reuse_fields),
    _retained_build(TRANSACTION_HOST_ARCHIVE, RETAINED_TRANSACTION_HOST_WORKERS, True):
        (TRANSACTION_HOST_NAME, transaction_host_fields),
    _retained_build(RETAINED_TARGET_ARCHIVE, RETAINED_TARGET_WORKERS, True):
        (RETAINED_TARGET_NAME, retained_target_fields),
    _retained_build(RECOVERY_DISPATCH_ARCHIVE, STAGED_REFUSAL_WORKERS, True):
        (STAGED_REFUSAL_NAME, staged_refusal_fields),
    _retained_build(AUDIT_ARCHIVE, AUDIT_WORKERS): ("audit", retained_fields),
    _retained_build(AUDIT_ARCHIVE, DELAYED_WORKERS): ("delayed", partial(retained_fields, delayed=True)),
    _retained_build(PROGRESS_ARCHIVE, PROGRESS_WORKERS): ("progress", progress_fields),
    _retained_build(PROGRESS_ARCHIVE, PROGRESS_WORKERS, True):
        ("bootstrap", partial(progress_fields, bootstrap=True)),
    _retained_build(READ_ARCHIVE, PROGRESS_WORKERS, True): ("read-guard", read_guard_fields),
    _retained_build(JOURNAL_REJECTION_ARCHIVE, JOURNAL_REJECTION_WORKERS, True):
        ("journal-rejection", journal_rejection_fields),
    _retained_build(JOURNAL_REJECTION_ARCHIVE, TERMINAL_LOSS_WORKERS, True):
        ("terminal-loss", terminal_loss_fields),
    _retained_build(JOURNAL_REJECTION_ARCHIVE, TERMINAL_CROSSED_WORKERS, True):
        ("terminal-crossed", terminal_crossed_fields),
    _retained_build(JOURNAL_REJECTION_ARCHIVE, TERMINAL_NODE_CROSSED_WORKERS, True):
        ("terminal-node-crossed", partial(_terminal_recovery_fields, workers=TERMINAL_NODE_CROSSED_WORKERS)),
    _retained_build(UNIQUE_CONFIG_ARCHIVE, UNIQUE_CONFIG_WORKERS, True): (
        "unique-config", partial(_configuration_fields, edition="UNIQUE_CONFIG_",
                                 archive=UNIQUE_CONFIG_ARCHIVE, build_pin=UNIQUE_CONFIG_BUILD)),
    _retained_build(RECOVERY_DISPATCH_ARCHIVE, UNIQUE_CONFIG_WORKERS, True): (
        "recovery-dispatch", partial(_configuration_fields, edition="CELL_REPLY_",
                                     archive=RECOVERY_DISPATCH_ARCHIVE, build_pin=RECOVERY_DISPATCH_BUILD)),
    _retained_build(WALLET_CANCEL_ARCHIVE, UNIQUE_CONFIG_WORKERS, True): (
        "wallet-cancel", partial(_configuration_fields, edition="CELL_REPLY_",
                                 archive=WALLET_CANCEL_ARCHIVE, build_pin=WALLET_CANCEL_BUILD)),
    _retained_build(CELL_REPLY_ARCHIVE, UNIQUE_CONFIG_WORKERS, True): (
        "cell-reply", partial(_configuration_fields, edition="CELL_REPLY_",
                              archive=CELL_REPLY_ARCHIVE, build_pin=CELL_REPLY_BUILD)),
}
RETAINED_SCENARIO_NAMES = frozenset(name for name, _ in RETAINED_SCENARIOS.values())


def retained_receipt_fields(summary, *, expected=None):
    """Validate the complete build identity and any externally selected scenario name."""
    return retained_receipt_scenario(summary, expected=expected)[1]


def retained_build_scenario(build):
    """Select the reviewed ledger run from the archive, worker pair and bootstrap."""
    identity = _retained_build(build.get("archive"), build, "browserBootstrap" in build)
    require(all(type(value) is str for value in identity[:3]) and identity in RETAINED_SCENARIOS)
    return RETAINED_SCENARIOS[identity]


def retained_receipt_scenario(summary, *, expected=None):
    """Return the scenario name selected by the validated build and its receipt fields."""
    name, validate = retained_build_scenario(summary["buildSha256"])
    require(expected is None or name == expected)
    return name, validate(summary)
