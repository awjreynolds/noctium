"""Exercise the browser and indexer recorder without Chrome, a ledger or an indexer."""
from contextlib import contextmanager, nullcontext
import copy
import hashlib
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
import json
import os
from pathlib import Path
import runpy
import subprocess
import sys
import tempfile
import threading
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
record = runpy.run_path(str(ROOT / "scripts/localnet/record-browser-indexer-state.py"))
live = record["live"]
receipts = live["receipts"]
SCOPE = record["main"].__globals__
CHECK = ROOT / "scripts/localnet/check-indexer-sdk-state.mjs"
CIRCUIT, PLAN = "c" * 64, "d" * 64
ADDRESS, CALL_HASH, PREVIOUS_HASH, DEPLOY_HASH = "a" * 64, "5" * 64, "4" * 64, "2" * 64
STATES = {"Deploy": bytes(1486), "Call": bytes([1]) * 1486}
EXTRINSICS = {"Deploy": b"deploy", "Call": b"call"}


def row(event, height, block):
    return {"event": event, "height": str(height), "finalizedHeight": str(height),
            "blockHash": block, "finalizedHash": block, "contractAddress": ADDRESS,
            "transactionId": hashlib.sha256(event.encode()).hexdigest(), "extrinsicIndex": 1,
            "extrinsicHash": hashlib.blake2b(EXTRINSICS[event], digest_size=32).hexdigest(),
            "contractStateSha256": hashlib.sha256(STATES[event]).hexdigest()}


ENVIRONMENT = {"system": "macOS", "version": "15.1", "architecture": "arm64",
               "chrome": "Google Chrome 148.0.0.1"}
BROWSER = {
    "passed": True, "workerRestarted": True, "recovered": True, "privateCommits": 1,
    "dropAck": False, "crossedApprovalsRefused": True, "preparedCancellationDurable": True,
    "planSha256": PLAN, "digest": hashlib.sha256(STATES["Call"]).hexdigest(),
    "finality": {"deployment": row("Deploy", 2, DEPLOY_HASH), "call": row("Call", 5, CALL_HASH)}}


class Services(BaseHTTPRequestHandler):
    """Answer the node and indexer queries for one deployment at block 2 and a call at 5."""

    hashes = {0: live["GENESIS"], 2: DEPLOY_HASH, 4: PREVIOUS_HASH, 5: CALL_HASH}

    def log_message(self, *_):
        pass

    def node(self, method, parameters):
        if method == "chain_getBlockHash":
            return f"0x{self.hashes[parameters[0]]}"
        if method == "chain_getFinalizedHead":
            return f"0x{'9' * 64}"
        if method == "chain_getHeader":
            return {"number": hex(self.server.finalized)}
        if method == "chain_getBlock":
            event = "Call" if parameters[0] == f"0x{CALL_HASH}" else "Deploy"
            return {"block": {"extrinsics": ["0x00", f"0x{EXTRINSICS[event].hex()}"]}}
        event = "Call" if parameters[1] == f"0x{CALL_HASH}" else "Deploy"
        return STATES[event].hex()

    def indexer(self, query):
        if ADDRESS not in query:
            return None
        event, block, height = ("Call", CALL_HASH, 5) if CALL_HASH in query else \
            ("Deploy", DEPLOY_HASH, 2)
        state = self.server.indexed.get(event, STATES[event])
        return {"state": state.hex(), "stateAt": {"hash": block, "height": height}}

    def do_POST(self):
        body = json.loads(self.rfile.read(int(self.headers["Content-Length"])))
        reply = {"data": {"contract": self.indexer(body["query"])}} if "query" in body else \
            {"result": self.node(body["method"], body["params"])}
        self.send_response(200)
        self.end_headers()
        self.wfile.write(json.dumps(reply).encode())


class Reconciliation(unittest.TestCase):
    def setUp(self):
        self.server = ThreadingHTTPServer(("127.0.0.1", 0), Services)
        self.server.finalized, self.server.indexed = 7, {}
        threading.Thread(target=self.server.serve_forever, daemon=True).start()
        self.endpoint = f"http://127.0.0.1:{self.server.server_port}"
        self.transactions = [dict(item, height=int(item["height"]), outcome="TxApplied")
                             for item in BROWSER["finality"].values()]
        self.folder = tempfile.TemporaryDirectory()
        self.work = Path(self.folder.name)
        (self.work / "manifest.json").write_text(json.dumps({"entries": [
            {"role": "circuit", "sha256": CIRCUIT}, {"role": "plan", "sha256": PLAN},
            {"role": "verifierKey", "sha256": "e" * 64}, {"role": "abi", "sha256": "f" * 64}]}))
        # The fake inspects the image of a container by its name.
        docker = self.work / "docker"
        docker.write_text(f"#!/bin/sh\ncase \"$4\" in n) echo {live['NODE_IMAGE']};; "
                          f"n-indexer) echo {live['INDEXER_IMAGE']};; esac\n")
        docker.chmod(0o755)

    def tearDown(self):
        self.server.shutdown()
        self.server.server_close()
        self.folder.cleanup()

    def fixture(self):
        artifacts = record["bundle_digests"](self.work)
        browser = {**copy.deepcopy(BROWSER), "manifestSha256": artifacts["manifestSha256"]}
        value = record["fixture"](browser, artifacts, 1, "0" * 40, ENVIRONMENT.copy())
        return value | {"nodeEndpoint": self.endpoint, "indexerEndpoint": self.endpoint}

    def reconcile(self, value, container="n"):
        path = self.work / "fixture.json"
        path.write_text(json.dumps(value))

        def observe(endpoint, after):
            self.assertEqual((endpoint, after), (self.endpoint, 1))
            return {"transactions": self.transactions, "finalizedHeight": self.server.finalized,
                    "blockHashes": {str(k): v for k, v in Services.hashes.items()}}

        with patch.dict(live, observe=observe), \
                patch.dict(os.environ, PATH=f"{self.work}:{os.environ['PATH']}"):
            return record["reconcile"](path, container)

    def refuse(self, value, message, container="n"):
        with self.assertRaisesRegex(live["ReplayError"], message):
            self.reconcile(value, container)

    def test_the_environment_is_required(self):
        for field in ENVIRONMENT:
            with self.subTest(field=field):
                value = self.fixture()
                value["environment"][field] = "other"
                self.refuse(value, f"invalid {field}")

    def test_the_receipt_satisfies_the_row_comparison(self):
        fixture = self.fixture()
        self.assertEqual(fixture["receiptPath"], "docs/development/indexer-sdk-state-receipt.json")
        self.refuse({**fixture, "receiptPath": "wrong"}, "indexer-sdk-state-receipt.json")
        value = self.reconcile(fixture)
        self.assertEqual(value["fixturePath"], "tests/indexer-sdk-state-fixture.json")
        self.assertEqual(value["environment"], ENVIRONMENT)
        self.assertEqual(value.get("transactions"), self.transactions)
        self.assertEqual((value["stateBytes"], value["stateSha256"]), (1486, BROWSER["digest"]))
        self.assertEqual(value["fixtureSha256"],
                         hashlib.sha256((self.work / "fixture.json").read_bytes()).hexdigest())
        self.assertEqual(value["previousStateSha256"],
                         BROWSER["finality"]["deployment"]["contractStateSha256"])
        self.assertEqual(value["rejected"],
                         ["unfinalized", "previous-state-observation", "mismatched-block"])
        self.assertEqual(value["call"]["transactionId"],
                         BROWSER["finality"]["call"]["transactionId"])
        current = {CIRCUIT: ["w.lean", "claim.zkir"], PLAN: ["w.lean", "claim.impact.json"]}
        name = "docs/development/indexer-sdk-state-receipt.json"
        self.assertEqual(receipts.compare(name, value, current)["state"], "identical")
        self.assertEqual(receipts.compare(name, value, {CIRCUIT: current[CIRCUIT]})["state"],
                         "different")

    def test_only_the_two_applied_browser_transactions_are_accepted(self):
        deployment, call = self.transactions
        for rows, reason in (
                ([deployment, dict(call, transactionId="0" * 64)], "did not finalize the transactionId"),
                ([dict(deployment, blockHash="0" * 64), call], "did not finalize the blockHash"),
                ([deployment, dict(call, outcome="TxPartialSuccess")], "applied 1 transactions in part"),
                ([deployment, call, call], "expected only the browser deployment and call")):
            with self.subTest(reason=reason):
                self.transactions = rows
                self.refuse(self.fixture(), reason)

    def test_a_missing_host_property_is_refused(self):
        for name, wrong in (("workerRestarted", False), ("recovered", None), ("privateCommits", 2),
                            ("dropAck", True), ("crossedApprovalsRefused", None),
                            ("preparedCancellationDurable", False), ("passed", False),
                            ("manifestSha256", "0" * 64), ("planSha256", CIRCUIT),
                            ("digest", "0" * 64)):
            value = self.fixture()
            value["browser"][name] = wrong
            with self.subTest(name=name):
                self.refuse(value, "indexer check failed")

    def test_the_services_must_agree_with_the_browser(self):
        self.refuse(self.fixture(), "image differs", container="other")
        self.server.indexed["Call"] = bytes([2]) * 1486
        self.refuse(self.fixture(), "indexer state differs from node")
        self.server.indexed = {"Deploy": STATES["Call"]}
        self.refuse(self.fixture(), "earlier indexer state differs")
        self.server.indexed, self.server.finalized = {}, 4
        self.refuse(self.fixture(), "not finalized")

    def test_both_transactions_must_be_in_their_blocks(self):
        record["check_inclusion"](self.endpoint, BROWSER)
        for name in ("deployment", "call"):
            for field, wrong in (("extrinsicHash", "0" * 64), ("extrinsicIndex", 0),
                                 ("height", "4")):
                browser = copy.deepcopy(BROWSER)
                browser["finality"][name][field] = wrong
                with self.subTest(name=name, field=field), \
                        self.assertRaisesRegex(live["ReplayError"], f"contain the {name}"):
                    record["check_inclusion"](self.endpoint, browser)


class BrowserCall(unittest.TestCase):
    def test_the_page_runs_in_normal_mode_on_a_copy(self):
        def run(command, **_):
            web = Path(command[command.index("--web") + 1])
            seen.append(json.loads((web / "mode.json").read_text()))
            return subprocess.CompletedProcess(command, code, page, "provider: 4711")
        with tempfile.TemporaryDirectory() as folder:
            web = Path(folder)
            (web / "mode.json").write_text('{"dropAck": true}')
            options = type("Options", (), dict(web=web, provider="p", parameters="q", chrome="c"))
            seen, code, page = [], 0, '{"passed": true}'
            with patch.object(SCOPE["subprocess"], "run", run):
                self.assertEqual(record["browser_call"](options, "http://n"), {"passed": True})
                for code, page, message in (
                        (1, "4711", "browser run failed: its output names no known cause$"),
                        (1, '{"passed": false, "error": "browser_recovery_failed"}',
                         "browser run failed: browser_recovery_failed$"),
                        (1, "Traceback:\n_queue.Empty: 4711", "browser run failed: _queue.Empty$"),
                        (1, '{"error": "Error: Wrong finalized client phase: 4711"}', "no known cause$"),
                        (1, '{"error": "Error: Missing prepared transaction ID: 4711"}',
                         "browser run failed: Missing prepared transaction ID$"),
                        (0, '{"passed": true, "note": "4711"}', "not public in a field$"),
                        (0, '{"followupReceipt": {"event": "4711"}}', "not public in event$")):
                    with self.subTest(page=page), \
                            self.assertRaisesRegex(live["ReplayError"], message) as refusal:
                        record["browser_call"](options, "http://n")
                    self.assertNotIn("4711", str(refusal.exception))
            self.assertEqual(seen, [{"dropAck": False}] * 8)
            self.assertEqual((web / "mode.json").read_text(), '{"dropAck": true}')


class Recording(unittest.TestCase):
    @contextmanager
    def run_main(self, **changes):
        """Run the command with a stubbed ledger and browser, and give its output directory."""
        ledger = nullcontext(("http://n", "container"))
        tools = {**live["replay"], "committed_revision": lambda: "0" * 40}
        with tempfile.TemporaryDirectory() as folder:
            bundle, output = Path(folder) / "bundle", Path(folder) / "out"
            bundle.mkdir()
            (bundle / "manifest.json").write_text('{"entries": []}')
            words = "--web w --provider p --parameters q --chrome c".split()
            calls = {"browser_environment": lambda _: ENVIRONMENT,
                     "browser_call": lambda *_: BROWSER, "check_inclusion": lambda *_: None,
                     "reconcile": lambda path, name: {"of": path.name, "container": name}} | changes
            with patch.dict(live, replay=tools, disposable_ledger=lambda *_: ledger), \
                    patch.dict(SCOPE, calls), patch.object(sys, "argv", [
                        "record", *words, "--bundle", str(bundle), "--output", str(output)]):
                yield output

    def test_both_files_are_written_after_every_check(self):
        with self.run_main() as output:
            record["main"]()
            value = json.loads((output / record["FIXTURE"]).read_text())
            self.assertEqual((value["revision"], value["browser"]), ("0" * 40, BROWSER))
            self.assertEqual(json.loads((output / record["RECEIPT"]).read_text()),
                             {"of": record["FIXTURE"], "container": "container"})

    def test_a_missing_transaction_or_a_disagreement_leaves_no_receipt(self):
        def refuse(*_):
            raise live["ReplayError"]("refused")
        for name in ("check_inclusion", "reconcile"):
            with self.subTest(name=name), self.run_main(**{name: refuse}) as output:
                with self.assertRaisesRegex(live["ReplayError"], "refused"):
                    record["main"]()
                self.assertFalse((output / record["RECEIPT"]).exists())


if __name__ == "__main__":
    unittest.main()
