"""Exercise the host recovery recorder without Chrome, a ledger or a funded test."""
from contextlib import contextmanager, nullcontext, redirect_stdout
import copy
import hashlib
import io
import json
import platform
import re
from pathlib import Path
import runpy
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
record = runpy.run_path(str(ROOT / "scripts/localnet/record-host-recovery.py"))
live, SCOPE = record["live"], record["main"].__globals__
ReplayError = live["ReplayError"]
RUN = subprocess.run
recovery = record["recovery"]
STATES = {"Deploy": bytes(1486), "Call": bytes([1]) * 1486}
KEY = recovery["KEY_TAG"].ljust(53, b"\0") + bytes([9, 0, 0, 0, 0, 3, 9])
ROLES = {"circuit": b"circuit", "plan": b"plan", "witnessControl": b"control",
         "verifierKey": KEY}


def sha256(value):
    return hashlib.sha256(value).hexdigest()


def receipt(host, event):
    extrinsic = f"{host} {event}".encode()
    height = {"Deploy": "9", "Call": "10"}[event]
    return {"event": event, "height": height, "finalizedHeight": height,
            "blockHash": sha256(extrinsic), "finalizedHash": sha256(extrinsic),
            "transactionId": sha256(b"transaction " + extrinsic), "extrinsicIndex": 0,
            "contractAddress": sha256(host.encode()),
            "extrinsicHash": hashlib.blake2b(extrinsic, digest_size=32).hexdigest(),
            "contractStateBytes": 1486, "contractStateSha256": sha256(STATES[event])}


RECORDED = {"k": 9, "stateBytes": 1486, "circuitSha256": sha256(b"circuit"),
            "verifierKeySha256": sha256(KEY), "deploymentSha256": sha256(STATES["Deploy"]),
            "callSha256": sha256(STATES["Call"])}


def page_report(shared):
    """Run the real recovery page in Node, with a stand-in for the native client and the node."""
    given = {"deployment": receipt("browser", "Deploy"), "receipt": receipt("browser", "Call"),
             "state": STATES["Call"].hex(), "maxDust": record["MAX_DUST"],
             "proof": shared | {"entrypoint": "claim", "proofMs": 1, "publicIntentBytes": 1}}
    result = subprocess.run(["node", ROOT / "sdk/typescript/test/browser-recovery-report.mjs"],
                            input=json.dumps(given), capture_output=True, text=True, check=True,
                            timeout=60)
    return json.loads(result.stdout)


def another(value):
    """Give a wrong value, of another type where Python would compare the two as equal."""
    return {bool: 1, list: []}.get(type(value), value == 1 or "other")


class Node:
    """Answer the node queries for the four transactions of the two hosts."""

    def __init__(self):
        self.blocks = {f"0x{receipt(host, event)['blockHash']}": (host, event)
                       for host in ("rust", "browser") for event in STATES}
        self.states = dict(STATES)
        self.height = None

    def rpc(self, _endpoint, method, *parameters):
        if method == "chain_getBlock":
            self.height = parameters[0]
            return {"block": {"extrinsics": [
                "0x" + " ".join(self.blocks[parameters[0]]).encode().hex()]}}
        if method == "chain_getBlockHash":
            return self.height
        return "0x" + self.states[self.blocks[parameters[1]][1]].hex()

    def observe(self, _endpoint, after):
        rows = [receipt(host, event) for host, event in self.blocks.values()]
        return {"transactions": [
            {"event": f"Contract{row['event']}", "outcome": "TxApplied", "height": int(row["height"]),
             "stateBytes": row["contractStateBytes"], "stateSha256": row["contractStateSha256"],
             **{name: row[name] for name in ("transactionId", "contractAddress", "blockHash",
                                             "extrinsicHash", "extrinsicIndex")}}
            for row in rows if int(row["height"]) > after]}


class HostRecovery(unittest.TestCase):
    def setUp(self):
        folder = tempfile.TemporaryDirectory()
        self.addCleanup(folder.cleanup)
        self.root = Path(folder.name)
        self.bundle, parameters = self.root / "bundle", self.root / "parameters"
        for path in (self.bundle, parameters, self.root / "package"):
            path.mkdir()
        for role, value in ROLES.items():
            (self.bundle / role).write_bytes(value)
        self.manifest(live["PROFILE"])
        (parameters / "bls_midnight_2p9").write_bytes(b"srs")
        (self.root / "package" / record["WASM"]).write_bytes(b"wasm")
        (self.root / "provider").write_bytes(b"provider")
        manifest = sha256((self.bundle / "manifest.json").read_bytes())
        shared = {"k": 9, "profile": live["PROFILE"], "manifestSha256": manifest,
                  "parametersSha256": sha256(b"srs")}
        shared.update(verifierKeySha256=sha256(KEY), circuitSha256=sha256(b"circuit"))
        transaction = receipt("rust", "Call")["transactionId"]
        self.rust = shared | {
            "approval": {"brokerDecision": "approve", "declinedDecision": "deny",
                         "declinedBroadcasts": 0, "privateCommitsBeforeFinality": 0},
            "entrypoint": "TypedWitness.ScalarWitness.claim", "approvalDenied": True,
            "privateCommits": 1, "maxDust": record["MAX_DUST"], "privateRevision": "r2",
            "privateCommitAfterFinality": True,
            "providerCalls": ["cache", "cache", "lookup", "cache", "lookup"],
            "exactState": {"bytes": 1486, "sha256": RECORDED["callSha256"]},
            "recovery": {"boundary": "clientDroppedBeforeSubmitAck", "journalReloaded": True,
                         "submittedSha256": transaction, "recoveredSha256": transaction, "journalReloadCount": 1,
                         "broadcasts": 1},
            "genesis": live["GENESIS"], "compilerDigest": "1" * 64,
            "circuitSha256": sha256(b"circuit"), "impactSha256": sha256(b"plan"),
            "witnessControlSha256": sha256(b"control"),
            "sourceResult": "14", "privateValue": "14",
            "approvalRequest": {"attemptId": "5" * 64, "contractAddress": sha256(b"rust")},
            "deployment": receipt("rust", "Deploy"), "receipt": receipt("rust", "Call")}
        self.browser = page_report(shared)
        self.browser["submittedWorkerId"] = sha256(b"submitting worker")
        self.browser["localnet"]["approvalDenied"] = True
        self.browser["localnet"]["approval"].update(brokerDecision="approve", declinedDecision="deny",
                                                   declinedBroadcasts=0)
        self.browser["localnet"]["broadcasts"] = 1
        self.race = {"workerIds": ["a", "b"], "broadcasts": 1, "privateCommits": 1,
                     "sealedBeforeSha256": "7" * 64, "sealedAfterSha256": "7" * 64,
                     "submittedSha256": "6" * 64, "cachedSha256": "6" * 64, "receiptId": "6" * 64,
                     "cachedBroadcasts": 0, "cachedPrivateCommits": 0,
                     "staleWriter": {"status": "refused", "reason": "stale-revision",
                                     "expectedRevision": "2", "actualRevision": "3"}}
        counts = {"broadcasts": 0, "privateCommits": 0, "storeRetries": 1}
        report = shared | self.race | {"workerCounts": {"a": counts, "b": dict(counts)}, "casCreated": 1, "transactionDigest": "7" * 64,
                                       "receipt": {"transactionId": "6" * 64}}
        self.raced, self.races = subprocess.CompletedProcess([], 0, json.dumps(report)), []
        self.node, self.states = Node(), self.root / "states.json"
        self.states.write_text(json.dumps(RECORDED))

    def manifest(self, profile):
        entries = [{"role": role, "path": role, "sha256": sha256(value)}
                   for role, value in ROLES.items()]
        (self.bundle / "manifest.json").write_text(json.dumps({
            "profile": profile, "entries": entries, "compiler": {"sourceDigest": "1" * 64}}))

    def start(self, command, **options):
        if command == [Path(sys.executable), "--version"]:
            return subprocess.CompletedProcess(command, 0, "Google Chrome 148.0.0.1\n")
        if command[0] == "cargo":
            return None
        if "--race" in command:
            self.races.append(command)
            return self.raced
        return RUN(command, **options)

    @contextmanager
    def patched(self):
        revisions = iter(self.revisions)
        words = [word for name in ("package", "provider", "parameters", "bundle")
                 for word in (f"--{name}", str(self.root / name))]
        words += ["--chrome", sys.executable, "--output", str(self.output)]
        tools = {**live["replay"], "committed_revision": lambda: next(revisions)}
        with patch.dict(live, replay=tools, rpc=self.node.rpc, observe=self.node.observe,
                        disposable_ledger=lambda *_: nullcontext(("http://n", "container"))), \
                patch.dict(record["indexed"], browser_call=lambda *_: self.browser.copy()), \
                patch.dict(recovery["check"].__globals__, reference_states=lambda: json.loads(self.states.read_bytes())), \
                patch.dict(SCOPE, rust_call=lambda *_: self.rust,
                           web_directory=lambda *_: None), \
                patch.object(subprocess, "run", self.start), \
                patch.object(sys, "argv", ["record", *words]):
            yield

    def record(self, revisions=("2" * 40, "2" * 40)):
        self.output, self.revisions = self.root / "record.json", revisions
        with self.patched(), redirect_stdout(io.StringIO()):
            record["main"]()
        return json.loads(self.output.read_text())

    def refuse(self, message, **options):
        with self.assertRaisesRegex((ReplayError, recovery["RecoveryError"]), message):
            self.record(**options)
        self.assertFalse(self.output.exists())

    def test_writers_do_not_supply_constant_recovery_outcomes(self):
        for name in ("runtime/tests/typed_witness_localnet.rs", "sdk/web/tests/browser-localnet.ts"):
            with self.subTest(writer=name):
                source = (ROOT / name).read_text()
                literal = r'\b(?:brokerDecision|declinedDecision|approvalDenied|broadcasts|' \
                          r'privateCommitsBeforeFinality|declinedBroadcasts|privateCommitAfterFinality)' \
                          r'(?:"?\s*:|"\]\s*=)\s*(?:json!\()?\s*(?:"approve"|"deny"|true|false|[01]\b)'
                self.assertIsNone(re.search(literal, source))

    def test_missing_signing_events_do_not_turn_into_approval(self):
        report = page_report({})["localnet"]
        self.assertFalse(report["approvalDenied"])
        self.assertNotIn("brokerDecision", report["approval"])
        self.assertNotIn("declinedDecision", report["approval"])

    def test_fresh_recovery_counts_provider_requests(self):
        with tempfile.TemporaryDirectory() as folder:
            parameters = Path(folder)
            (parameters / "bls_midnight_2p9").write_bytes(b"parameters")
            report = json.loads((ROOT / "sdk/web/tests/fresh-localnet.json").read_bytes())
            del report["deploymentAndCallSubmissions"], report["observations"]
            report["parametersSha256"] = sha256(b"parameters")
            identity = {"k": 9, "manifestSha256": report["manifestSha256"]}
            counts = {"chain.submit.v1": 2, "chain.observe.v1": 3}
            check = record["fresh_report"]
            self.assertEqual(check(report, counts, identity, parameters)["observations"], 3)
            for key in counts:
                with self.assertRaisesRegex(ReplayError, "two submissions and an observation"):
                    check(report, counts | {key: 0}, identity, parameters)
            with self.assertRaisesRegex(ReplayError, "manifestSha256"):
                check(report, counts, identity | {"manifestSha256": "0" * 64}, parameters)

    def test_the_record_holds_both_halves_and_measured_digests(self):
        value = self.record()
        expected = self.browser.copy()
        expected["workerBeforeRestart"] = expected.pop("submittedWorkerId")
        expected["workerAfterRestart"] = expected.pop("recoveredWorkerId")
        self.assertEqual((value["rust"], value["browserResult"]), (self.rust, expected | {"twoWorkers": self.race}))
        self.assertEqual(value["browserResult"]["twoWorkers"], self.race)
        self.assertEqual((value["k"], value["revision"]), (9, "2" * 40))
        self.assertEqual(value["browserWasmSha256"], sha256(b"wasm"))
        self.assertEqual(value["providerSha256"], sha256(b"provider"))
        self.assertEqual(value["bundleManifestSha256"], self.rust["manifestSha256"])
        self.assertEqual(value["proofParametersSha256"], sha256(b"srs"))
        self.assertEqual(value["bundleVerifierKeySha256"], sha256(KEY))
        self.assertEqual(value["nodeStates"]["browser"]["call"],
                         {"bytes": 1486, "sha256": RECORDED["callSha256"]})
        self.assertEqual(value["browser"], "Google Chrome 148.0.0.1")
        self.assertEqual(value["environment"]["chrome"], value["browser"])
        environment = value["environment"]
        self.assertEqual(environment["architecture"], platform.machine())
        if platform.system() == "Darwin":
            self.assertEqual((environment["system"], environment["version"]), ("macOS", platform.mac_ver()[0]))
        else:
            self.assertEqual((environment["system"], environment["version"]), (platform.system(), platform.release()))

    def test_each_sdk_worker_checks_both_replies(self):
        for host, restart in (("node", "recoveredInFreshProcess"), ("browser", "workerRestarted")):
            for dropped, prefix in ((False, "normalStale"), (True, "stale")):
                report = {restart: True, "providerCalls": recovery["CALLBACKS"], "signingRefused": True,
                          "declinedBroadcasts": 0, prefix + "PrivateRevisionRejected": True,
                          prefix + "JournalRevisionRejected": True}
                check = recovery["sdk_recovery"]
                self.assertEqual(check(host, report, dropped)["declinedBroadcasts"], 0)
                for field in report:
                    for bad in (None, another(report[field])):
                        with self.subTest(host=host, dropped=dropped, field=field, bad=bad):
                            changed = dict(report)
                            if bad is None:
                                del changed[field]
                            else:
                                changed[field] = bad
                            with self.assertRaisesRegex(recovery["RecoveryError"], host + " recovery controls"):
                                check(host, changed, dropped)

    def test_sdk_record_requires_the_same_audit_and_all_four_workers(self):
        row = {"declinedBroadcasts": 0, "stalePrivate": True, "staleJournal": True,
               "signingRefused": True, "callbacks": recovery["CALLBACKS"], "restart": True}
        summary = {"buildSha256": {key: "a" * 64 for key in (
            "archive", "application", "binding", "web/app.js", "web/recover.js",
            "web/TypedWitness.ScalarWitness.claim.js")}}
        groups = {mode: {host: row.copy() for host in ("node", "browser")} for mode in ("normal", "dropped")}
        record = {"qualification": summary, "recovery": groups}
        check = recovery["check_sdk"]
        check(record, summary)
        with self.assertRaisesRegex(recovery["RecoveryError"], "qualification"):
            check(record, {})
        for key in summary["buildSha256"]:
            changed = copy.deepcopy(summary)
            del changed["buildSha256"][key]
            with self.assertRaisesRegex(recovery["RecoveryError"], "digest"):
                check(record | {"qualification": changed}, changed)
        for mode, hosts in groups.items():
            with self.assertRaisesRegex(recovery["RecoveryError"], "scenario"):
                check(record | {"recovery": {mode: hosts}}, summary)
            for host in hosts:
                altered = copy.deepcopy(record)
                del altered["recovery"][mode][host]
                with self.assertRaisesRegex(recovery["RecoveryError"], "worker"):
                    check(altered, summary)
                for key in row:
                    altered = copy.deepcopy(record)
                    del altered["recovery"][mode][host][key]
                    with self.assertRaisesRegex(recovery["RecoveryError"], "controls"):
                        check(altered, summary)

    def test_agreeing_hosts_cannot_change_the_key_size(self):
        value = self.record()
        for holder in (value, value["rust"], value["browserResult"]):
            holder["k"] = 7
        with self.assertRaisesRegex(recovery["RecoveryError"], "circuit size"):
            recovery["check"](value, RECORDED)

    def test_reader_checks_the_race_against_its_own_call(self):
        reader = runpy.run_path(str(ROOT / "scripts/localnet/read-recovery-record.py"))
        refs = reader["read_reference"](ROOT, ROOT / reader["MANIFEST"])
        value = self.record()
        race = value["browserResult"]["twoWorkers"]
        result = "cached recovery is submitted call"
        self.assertEqual(reader["read"](value, refs)[result][0], "shown")
        race["receiptId"] = self.browser["localnet"]["receipt"]["transactionId"]
        self.assertEqual(reader["read"](value, refs)[result][0], "contradicted")

    def test_recovery_requires_a_different_worker(self):
        self.browser["submittedWorkerId"] = self.browser["recoveredWorkerId"]
        with self.assertRaisesRegex(recovery["RecoveryError"], "reused the submitting worker"):
            self.record()

    def test_both_race_workers_must_report_and_their_writes_are_added(self):
        page = json.loads(self.raced.stdout)
        self.assertEqual(record["both_workers"](page, "storeRetries"), 2)
        for worker, field in (("a", "broadcasts"), ("b", "broadcasts"), ("a", "privateCommits"),
                              ("b", "privateCommits")):
            for value in (1, None, False):
                report = copy.deepcopy(page)
                report["workerCounts"][worker][field] = value
                name = {"broadcasts": "cachedBroadcasts", "privateCommits": "cachedPrivateCommits"}[field]
                with self.subTest(worker=worker, field=field, value=value), \
                        self.assertRaisesRegex(recovery["RecoveryError"], f"browser race {name}"):
                    record["race_record"](report)
        for worker in ("a", "b"):
            report = copy.deepcopy(page)
            del report["workerCounts"][worker]
            with self.assertRaisesRegex(recovery["RecoveryError"], "browser race cachedBroadcasts"):
                record["race_record"](report)

    def test_the_real_page_counts_its_second_attempt_to_store_by_itself(self):
        localnet = self.browser["localnet"]
        self.assertEqual((localnet["storeRetries"], localnet["privateCommits"]), (1, 1))

    def test_hosts_that_agree_on_another_value_than_the_fixture_are_refused(self):
        value = self.record()
        value["rust"] |= {"sourceResult": "15", "privateValue": "15"}
        value["browserResult"]["result"] = 15
        with self.assertRaisesRegex(recovery["RecoveryError"], "another private result"):
            recovery["check"](value, RECORDED)

    def test_a_failed_race_of_two_workers_leaves_no_record(self):
        self.record()
        [command] = self.races
        self.assertEqual(command[command.index("--endpoint") + 1], "http://n")
        self.output.unlink()
        reason = "Competing worker did not load the same attempt"
        self.raced = subprocess.CompletedProcess([], 1, json.dumps({"error": f"Error: {reason}"}))
        self.refuse(f"race of two Chrome workers failed: {reason}")

    def test_a_half_of_another_bundle_or_chain_is_refused(self):
        for host, names in (("rust", ("manifestSha256", "circuitSha256", "impactSha256", "genesis",
                                      "witnessControlSha256", "compilerDigest", "profile",
                                      "parametersSha256", "sourceResult", "privateValue",
                                      "k")),
                            ("browser", ("manifestSha256", "profile", "parametersSha256", "k",
                                         "result"))):
            for name in names:
                report = getattr(self, host)
                with self.subTest(host=host, name=name):
                    setattr(self, host, {**report, name: "another"})
                    self.refuse(f"(?i){host} host used another {name}")
                setattr(self, host, report)

    def test_a_receipt_that_the_node_does_not_confirm_is_refused(self):
        for host in ("rust", "browser"):
            for event in ("deployment", "receipt"):
                for name, message in (("extrinsicHash", "does not contain"),
                                      ("contractStateSha256", "another state")):
                    report = getattr(self, host)
                    changed = copy.deepcopy(report)
                    changed.get("localnet", changed)[event][name] = "0"
                    with self.subTest(host=host, event=event, name=name):
                        setattr(self, host, changed)
                        self.refuse(message)
                    setattr(self, host, report)

    def test_a_transaction_missing_from_the_finalized_events_is_refused(self):
        observe = self.node.observe
        for change in (lambda rows: rows[1:], lambda rows: [*rows, rows[0]]):
            self.node.observe = lambda endpoint, after, change=change: {
                "transactions": change(observe(endpoint, after)["transactions"])}
            self.refuse("finalized rows for the deployment")

    def test_an_approval_request_with_other_values_is_refused(self):
        attempt, address = "5" * 64, sha256(b"rust")
        for request, message in (
                (None, "another Rust approval request"),
                ({"contractAddress": address}, "another Rust approval request"),
                ({"attemptId": attempt, "contractAddress": address, "intentSha256": attempt},
                 "another Rust approval request"),
                ({"attemptId": "5" * 40, "contractAddress": address},
                 "no digest for the Rust approval request"),
                ({"attemptId": address, "contractAddress": attempt},
                 "another Rust approval contract"),
                ({"attemptId": address, "contractAddress": address}, "one value for both")):
            with self.subTest(request=request):
                self.rust["approvalRequest"] = request
                self.refuse(message)

    def test_an_altered_or_foreign_bundle_is_refused(self):
        (self.bundle / "circuit").write_bytes(b"altered")
        self.refuse("circuit differs from its manifest")
        (self.bundle / "circuit").write_bytes(ROLES["circuit"])
        self.manifest("midnight-ledger-9-zkir-3.2.1")
        self.refuse("the bundle is for midnight-ledger-9")

    def test_a_changed_checkout_or_another_state_leaves_no_record(self):
        self.refuse("checkout changed", revisions=("2" * 40, "3" * 40))
        for name, message in (("stateBytes", "state size"), ("callSha256", "call state"),
                              ("deploymentSha256", "deployment state"),
                              ("circuitSha256", "circuit"), ("verifierKeySha256", "verifier key")):
            with self.subTest(name=name):
                self.states.write_text(json.dumps(RECORDED | {name: 1}))
                self.refuse(message)

    def test_a_key_with_an_unknown_header_is_refused(self):
        for key in (b"", KEY[:59], KEY[:59] + b"\x08", b"x" + KEY[1:]):
            with self.subTest(key=key[-8:]), \
                    self.assertRaisesRegex(recovery["RecoveryError"], "unknown header"):
                recovery["key_size"](key)

    def test_every_field_of_the_record_is_required(self):
        value = self.record()
        recovery["check"](value, RECORDED)
        unread = {"qualification", "revision", "browser", "limits",
                  "proofMs", "publicIntentBytes", "height", "extrinsicHash", "extrinsicIndex",
                  "contractStateBytes", "witnessControlSha256", "storeRetries"}

        def paths(item, path=()):
            for name, inner in item.items():
                if name not in unread or path[:1] == ("nodeTransactions",):
                    yield (*path, name)
                    if type(inner) is dict:
                        yield from paths(inner, (*path, name))

        subjects = {
            "issue": "issue", "k": "circuit size", "nodeImage": "node image",
            "bundleManifestSha256": "bundle", "bundleCircuitSha256": "circuit", "bundleImpactSha256": "plan",
            "bundleVerifierKeySha256": "verifier key", "proofParametersSha256": "parameters",
            "browserClientGenesis": "ledger", "profile": "profile", "manifestSha256": "bundle",
            "parametersSha256": "parameters", "privateRevision": "Rust private revision",
            "compilerDigest": "compiler",
            "privateCommitAfterFinality": "Rust commit order", "providerCalls": "Rust callbacks",
            "boundary": "Rust recovery", "journalReloaded": "Rust journal reload",
            "recoveredSha256": "recovered Rust transaction", "genesis": "ledger", "circuitSha256": "circuit",
            "impactSha256": "plan", "sourceResult": "private result", "privateValue": "private result",
            "callbacks": "browser callbacks", "result": "private result",
        }

        def reason(path, change):
            key = path[-1]
            if path[:2] == ("rust", "exactState") and len(path) == 3:
                return "another Rust exact state"
            if path[:2] == ("rust", "approvalRequest") and len(path) == 3:
                return ("another" if change == "absent" else "no digest for the") + \
                    " Rust approval request"
            if change == "absent":
                if path[-2:-1] == ("twoWorkers",):
                    return "another race fields"
                if path[-2:-1] == ("staleWriter",):
                    return "another stale fields"
                return f"no {key}"
            if key in ("workerBeforeRestart", "workerAfterRestart"):
                return "no digest for the browser workers"
            if key in ("browserWasmSha256", "providerSha256"):
                return "no digest for the measured files"
            if "twoWorkers" in path:
                if key in ("sealedBeforeSha256", "receiptId"):
                    return "no digest for the race"
                if key in ("expectedRevision", "actualRevision"):
                    return "another order of the stale revisions"
                if key == "sealedAfterSha256":
                    return "another browser sealed bytes"
                if key in ("submittedSha256", "cachedSha256"):
                    return "another browser cached call"
                if key in ("broadcasts", "privateCommits", "cachedBroadcasts", "cachedPrivateCommits"):
                    return "another browser race " + key
            if key == "verifierKeySha256":
                return "another verifier key"
            if path[0] == "browserResult" and key in ("submittedSha256", "recoveredSha256"):
                return "another browser recovered call"
            if key == "submittedSha256":
                return "no digest for the submitted Rust transaction"
            if path[0] == "nodeTransactions":
                field = {"event": "event", "outcome": "outcome", "height": "height",
                         "stateSha256": "state", "stateBytes": "state size"}.get(key, key)
                return f"another {'Rust' if path[1] == 'rust' else 'browser'} {path[2]} finalized {field}"
            if path[0] == "nodeStates":
                return f"another Rust {path[2]} state" + (" size" if key == "bytes" else "")
            host = "Rust" if path[0] == "rust" else "browser"
            if len(path) > 1 and path[-2] in ("deployment", "receipt"):
                row = "deployment" if path[-2] == "deployment" else "call"
                if key in ("transactionId", "contractAddress"):
                    return f"no digest for the {host} {row}"
                if key == "finalizedHeight":
                    return f"another order of the {host} transactions"
                part = {"event": "event", "blockHash": "block", "finalizedHash": "block",
                        "contractStateSha256": "state"}[key]
                return f"another {host} {row} {part}"
            if key == "entrypoint":
                return "another operation" if host == "Rust" else "another entrypoint"
            if key in subjects:
                return "another " + subjects[key]
            part = {"approvalDenied": "declined approval", "privateCommits": "commit count",
                    "maxDust": "funding limit", "broadcasts": "broadcast count"}.get(key, key)
            return f"another {host} {part}"

        for path in paths(value):
            for change in ("absent", "other"):
                changed = copy.deepcopy(value)
                holder = changed
                for name in path[:-1]:
                    holder = holder[name]
                if change == "other" and type(holder[path[-1]]) is dict:
                    continue
                if change == "absent":
                    del holder[path[-1]]
                else:
                    holder[path[-1]] = another(holder[path[-1]])
                with self.subTest(path=path, change=change):
                    with self.assertRaises(recovery["RecoveryError"]) as refused:
                        recovery["check"](changed, RECORDED)
                    if path[:1] == ("environment",) and len(path) == 2:
                        if path[-1] == "chrome":
                            expected = "the record has no chrome" if change == "absent" else "the record has another browser version"
                        elif change == "absent":
                            expected = "the record has another environment fields"
                        else:
                            expected = f"invalid browser environment {path[-1]}"
                    else:
                        expected = "the record has " + reason(path, change)
                    self.assertEqual(str(refused.exception), expected)

    def test_shared_or_disordered_transactions_are_refused(self):
        value = self.record()
        recovery["check"](value, RECORDED)
        rust, browser = value["rust"], value["browserResult"]["localnet"]
        for name in ("transactionId", "contractAddress"):
            changed = copy.deepcopy(value)
            for event in ("deployment", "receipt"):
                changed["rust"][event][name] = browser[event][name]
            with self.subTest(name=name), \
                    self.assertRaisesRegex(recovery["RecoveryError"], "both hosts name one"):
                recovery["check"](changed, RECORDED)
        changed = copy.deepcopy(value)
        changed["rust"]["receipt"]["finalizedHeight"] = rust["deployment"]["finalizedHeight"]
        with self.assertRaisesRegex(recovery["RecoveryError"], "another order"):
            recovery["check"](changed, RECORDED)
        changed = copy.deepcopy(value)
        changed["rust"]["receipt"]["contractAddress"] = "5" * 64
        with self.assertRaisesRegex(recovery["RecoveryError"], "another Rust contract"):
            recovery["check"](changed, RECORDED)
        changed = copy.deepcopy(value)
        changed["rust"]["recovery"] |= {"submittedSha256": None, "recoveredSha256": None}
        with self.assertRaisesRegex(recovery["RecoveryError"], "submitted Rust transaction"):
            recovery["check"](changed, RECORDED)

    def test_ledger_10_recovery_requires_node_transactions_and_refuses_alterations(self):
        value = json.loads(recovery["RECORD"].read_bytes())
        self.assertEqual(recovery["PROFILE"], "midnight-ledger-10-zkir-4.0.0-rc.2")
        self.assertEqual(value["rust"]["profile"], recovery["PROFILE"])
        historical = runpy.run_path(str(ROOT / "tests/pending_inputs.py"))["historical_receipt"]
        previous = historical(recovery["RECORD"].stem)
        if previous is not None and "nodeTransactions" not in previous:
            self.assertEqual(value, previous)
            with self.assertRaisesRegex(recovery["RecoveryError"], "^the record has no nodeTransactions$"):
                recovery["check"](value)
        else:
            recovery["check"](value)

        foreign = copy.deepcopy(value)
        foreign_profile = "midnight-ledger-9-zkir-3.2.1"
        foreign["rust"]["profile"] = foreign_profile
        foreign["browserResult"]["profile"] = foreign_profile
        with self.assertRaisesRegex(recovery["RecoveryError"], "the record has another profile"):
            recovery["check"](foreign)

        changed = copy.deepcopy(value)
        changed["nodeImage"] = value["nodeImage"][:-1] + ("0" if value["nodeImage"][-1] != "0" else "1")
        with self.assertRaisesRegex(recovery["RecoveryError"], "the record has another node image"):
            recovery["check"](changed)

    def test_only_the_synthetic_result_and_public_fields_are_admitted(self):
        admit = record["indexed"]["require_public"]
        rust, browser = record["expected_words"]("Rust"), record["expected_words"]("browser")
        admit("Rust", self.rust | {"providerCalls": ["cache", "lookup"], "recovery": {
            "boundary": "clientDroppedBeforeSubmitAck", "broadcasts": 1},
            "maxDust": record["MAX_DUST"]}, rust)
        admit("browser", self.browser, browser | record["indexed"]["EVENTS"])
        for host, words, name, value in (
                ("Rust", rust, "privateValue", "15"), ("Rust", rust, "privateValue", 14),
                ("Rust", rust, "sourceResult", "15"), ("Rust", rust, "providerCalls", ["other"]),
                ("browser", browser, "result", 15), ("browser", browser, "result", "14"),
                ("browser", browser, "result", 14.0), ("browser", browser, "profile", "other"),
                ("browser", browser, "maxDust", "4711"), ("Rust", rust, "maxDust", "4711"),
                ("Rust", rust, "circuitSha256", "4711"), ("Rust", rust, "k", "nine"),
                ("Rust", rust, "note", "4711" * 16), ("Rust", rust, "note", 4711),
                ("Rust", rust, "recovery", {"deep": [{"journal": "4711"}]})):
            with self.subTest(host=host, name=name, value=value):
                with self.assertRaisesRegex(ReplayError, f"{host} host .* not public") as refusal:
                    admit(host, {name: value}, words)
                self.assertNotIn("4711", str(refusal.exception))

    def test_the_rust_host_must_run_one_test_and_print_one_report(self):
        arguments = type("Arguments", (), {"bundle": self.bundle, "parameters": self.root})()
        passed = "test result: ok. 1 passed\n"
        secret = "private result 4711"
        failed = (f'thread panicked at tests/typed_witness_localnet.rs:7:9:\nwrong call receipt: {secret}'
                  "\n\nCaused by:\n    0: private commit missing\n")
        cases = ((0, '{"k": 9}\n' + passed, None), (1, '{"k": 9}\n' + passed, "no known cause"),
                 (101, failed, "rs:7:9; wrong call receipt; private commit missing$"),
                 (0, f'{{"privateValue": "{secret}"}}\n' + passed, "not public in privateValue$"),
                 (0, f'{{"{secret}": "{secret}"}}\n' + passed, "not public in a field$"),
                 (0, '{"k": 9}\ntest result: ok. 0 passed\n', "host failed"),
                 (0, passed, "0 reports"), (0, '{"k": 9}\n{"k": 9}\n' + passed, "2 reports"))
        for index, (code, output, message) in enumerate(cases):
            scratch = self.root / str(index)
            scratch.mkdir()
            result = subprocess.CompletedProcess([], code, output)
            with self.subTest(index=index), \
                    patch.object(subprocess, "run", return_value=result) as run:
                call = (arguments, "http://n", {"manifestSha256": "pin"}, scratch)
                if message:
                    with self.assertRaisesRegex(ReplayError, message) as refusal:
                        record["rust_call"](*call)
                    self.assertNotIn(secret, str(refusal.exception))
                    continue
                self.assertEqual(record["rust_call"](*call), {"k": 9})
                settings = run.call_args.kwargs["env"]
                self.assertEqual(settings["NOCTIUM_TYPED_WITNESS_MANIFEST_SHA256"], "pin")
                self.assertEqual((scratch / "journal").stat().st_mode & 0o777, 0o700)


if __name__ == "__main__":
    unittest.main()
