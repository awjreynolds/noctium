"""Plant faults in a record of the hosted run, and count broadcasts of a stand-in node."""
from contextlib import nullcontext, redirect_stderr, redirect_stdout
from copy import deepcopy
import hashlib
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
import io
import json
from pathlib import Path
import re
import runpy
import sys
from tempfile import TemporaryDirectory
import threading
from types import SimpleNamespace
import unittest
from unittest.mock import patch
import urllib.request

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts/localnet"))
import broadcast_counter

EVERY_PULL_REQUEST = True
CHECK = runpy.run_path(str(ROOT / "scripts/localnet/check-host-run.py"))
RUN = runpy.run_path(str(ROOT / "scripts/localnet/run-hosts.py"))
SCOPE = RUN["run_apps"].__globals__
COMMIT, OTHER = "a" * 40, "b" * 40
STATES = json.loads((ROOT / "tests/fixtures/scalar-witness/states.json").read_bytes())
APP_FILES = {name: hashlib.sha256(name.encode()).hexdigest()
             for name in ("app.js", "recover.js", f"{CHECK['CLIENT']}.js", "chunk-A.js")}


def sha(*words):
    return hashlib.sha256(" ".join(map(str, words)).encode()).hexdigest()


def chain(name, number):
    return [{"event": CHECK["EVENTS"][place], "outcome": "TxApplied", "height": 10 + place,
             "transactionId": sha(name, place, "id"), "extrinsicHash": sha(name, place, "bytes"),
             "contractAddress": sha(name), "stateSha256": STATES[CHECK["STATES"][place]]}
            for place in range(number)]


def a_case(name):
    counts = dict(CHECK["CASES"][name])
    rows = chain(name, counts["broadcasts"])
    entry = {"commit": COMMIT, "counts": counts, "sent": [row["extrinsicHash"] for row in rows],
             "finalized": rows}
    return entry | ({"app": dict(APP_FILES)} if name in CHECK["APP_CASES"] else {})


def a_record():
    cases = {name: a_case(name) for name in CHECK["CASES"]}
    calls = {name: case["finalized"][1]["transactionId"] for name, case in cases.items()}
    return {
        "commit": COMMIT, "target": CHECK["target"](),
        "node": {**CHECK["published_node"](), "reported": "3.0.0-62d488e6"},
        "tools": {"chrome": "148.0.0.1", "node": "24.14.1", "platform": "linux", "arch": "x64"},
        "build": {"manifest": sha("manifest")},
        "app": {"compiled": sha("client"), "used": sha("client"), "files": dict(APP_FILES)},
        "cases": cases,
        "recovery": {"rust": {"receipt": {"transactionId": calls["rust-restart"]}}, "browserResult": {
            "localnet": {"receipt": {"transactionId": calls["chrome-restart"]}},
            "twoWorkers": {"receiptId": calls["chrome-two-workers"]}}}}


def refusal(record, commit=COMMIT):
    """Return why a record is refused, or None. The recovery check has tests of its own."""
    with patch.dict(CHECK["RECOVERY"], check=lambda _record: None):
        try:
            CHECK["check"](record, commit)
        except SystemExit as error:
            return str(error)
    return None


class PlantedFaults(unittest.TestCase):
    def test_a_complete_record_passes_and_its_table_names_every_case(self):
        record = a_record()
        self.assertIsNone(refusal(record))
        with redirect_stdout(io.StringIO()) as output:
            CHECK["report"](record)
        for title in CHECK["TITLES"].values():
            self.assertIn(f"| {title} |", output.getvalue())
        self.assertIn("The node runs ledger 10.1.0.0-rc.0, not the target 10.1.0.0-rc.2", output.getvalue())

    def test_each_absent_unconfirmed_doubled_or_other_count_is_refused(self):
        tried = 0
        for name, expected in CHECK["CASES"].items():
            for count, number in expected.items():
                faults = {"absent": None, "is unconfirmed": "unconfirmed", "is not": number * 2 or 1,
                          "is not ": bool(number), "is not  ": str(number)}
                for words, value in faults.items():
                    record = a_record()
                    counts = record["cases"][name]["counts"]
                    if value is None:
                        del counts[count]
                    else:
                        counts[count] = value
                    with self.subTest(case=name, count=count, value=value):
                        tried += 1
                        reason = refusal(record)
                        self.assertIn(name, reason)
                        self.assertIn(count, reason)
                        self.assertIn("is missing" if value is None else words.strip(), reason)
        self.assertEqual(tried, 5 * (4 * 4 + 2 * 3 + 4))

    def test_a_count_that_stands_twice_in_the_file_is_refused(self):
        text = json.dumps(a_record())
        doubled = text.replace('"privateUpdates": 1', '"privateUpdates": 2, "privateUpdates": 1', 1)
        self.assertNotEqual(doubled, text)
        with TemporaryDirectory() as folder:
            path = Path(folder) / "record.json"
            path.write_text(doubled)
            with self.assertRaisesRegex(SystemExit, "gives privateUpdates twice"):
                CHECK["read"](path)

    def test_a_record_or_a_case_of_another_commit_is_refused(self):
        self.assertIn("another commit", refusal(a_record(), OTHER))
        for name in CHECK["CASES"]:
            record = a_record()
            record["cases"][name]["commit"] = OTHER
            self.assertIn(f"{name}.commit", refusal(record))

    def test_a_case_that_failed_or_did_not_run_is_named_with_the_others(self):
        record = a_record()
        del record["cases"]["node-lost"]
        record["cases"]["chrome-normal"] = {"commit": COMMIT, "failed": "RuntimeError: browser signing"}
        record["failed"] = "ReplayError: no node"
        reason = refusal(record)
        for words in ("node-lost did not run", "chrome-normal failed: RuntimeError: browser signing",
                      "the run failed: ReplayError: no node"):
            self.assertIn(words, reason)

    def test_another_broadcast_order_state_or_contract_is_refused(self):
        def extra(case):
            case["sent"].append(sha("extra"))

        def lost(case):
            case["finalized"].pop()

        def twice(case):
            case["sent"][-1] = case["sent"][0]

        def moved(case):
            case["finalized"][1]["height"] = case["finalized"][0]["height"]

        def refused(case):
            case["finalized"][1]["outcome"] = "TxPartialSuccess"

        def state(case):
            case["finalized"][-1]["stateSha256"] = sha("other state")

        def address(case):
            case["finalized"][-1]["contractAddress"] = sha("other contract")

        faults = {extra: "noted broadcasts", lost: "finalized transactions", twice: "other transactions",
                  moved: "order of the blocks", refused: "outcome", state: "another final state",
                  address: "more than one contract"}
        for name in CHECK["CASES"]:
            for plant, words in faults.items():
                record = a_record()
                plant(record["cases"][name])
                with self.subTest(case=name, fault=plant.__name__):
                    self.assertIn(words, refusal(record))

    def test_a_case_that_borrows_the_transactions_of_another_case_is_refused(self):
        record = a_record()
        for field in ("sent", "finalized"):
            record["cases"]["chrome-normal"][field] = deepcopy(record["cases"]["node-normal"][field])
        self.assertIn("two cases share one", refusal(record))

    def test_another_app_version_or_recovered_call_is_refused(self):
        def client(record):
            record["app"]["used"] = sha("edited client")

        def other_file(record):
            record["cases"]["chrome-lost"]["app"]["app.js"] = sha("other app")

        def no_file(record):
            for files in (record["app"]["files"], *(record["cases"][n]["app"] for n in CHECK["APP_CASES"])):
                del files["recover.js"]

        def version(record):
            record["node"]["version"] = "3.0.0"

        def goal(record):
            record["target"]["ledger"] = "10x1.0.0-rc.2"

        def call(record):
            record["recovery"]["rust"]["receipt"]["transactionId"] = sha("other call")

        for plant, words in {client: "another client", other_file: "other app files",
                             no_file: "app file is missing", version: "node.version",
                             goal: "target.ledger", call: "names another call"}.items():
            record = a_record()
            plant(record)
            with self.subTest(fault=plant.__name__):
                self.assertIn(words, refusal(record))

    def test_every_removed_or_added_field_is_refused(self):
        for name in a_record():
            record = a_record()
            del record[name]
            with self.subTest(removed=name):
                self.assertIsNotNone(refusal(record))
        for place in (lambda r: r, lambda r: r["cases"]["rust-restart"], lambda r: r["app"],
                      lambda r: r["cases"]["rust-restart"]["counts"], lambda r: r["cases"]):
            record = a_record()
            place(record)["extra"] = 1
            self.assertIsNotNone(refusal(record))

    def test_the_real_recovery_check_is_asked(self):
        with self.assertRaisesRegex(SystemExit, "host run: recovery: the record has no"):
            CHECK["check"](a_record(), COMMIT)


class StandInNode(BaseHTTPRequestHandler):
    def log_message(self, *_arguments):
        pass

    def do_POST(self):
        body = self.rfile.read(int(self.headers["Content-Length"]))
        self.server.seen.append(body)
        self.send_response(200)
        self.end_headers()
        self.wfile.write(b'{"answer": ' + str(len(self.server.seen)).encode() + b"}")


class Counting(unittest.TestCase):
    def setUp(self):
        self.node = ThreadingHTTPServer(("127.0.0.1", 0), StandInNode)
        self.node.seen = []
        self.addCleanup(self.node.server_close)
        threading.Thread(target=self.node.serve_forever, daemon=True).start()
        self.addCleanup(self.node.shutdown)

    def send(self, counter, body):
        request = urllib.request.Request(f"http://127.0.0.1:{counter.server_port}", json.dumps(body).encode())
        with urllib.request.urlopen(request, timeout=10) as answer:
            return json.load(answer)

    def test_only_sent_transactions_count_and_every_request_reaches_the_node(self):
        def hashed(data):
            return hashlib.blake2b(data, digest_size=32).hexdigest()

        def submit(data, method="author_submitExtrinsic"):
            return {"method": method, "params": ["0x" + data.hex()]}

        read = {"method": "chain_getBlockHash", "params": [0]}
        bodies = [read, submit(b"one"), [read, submit(b"two", "author_submitAndWatchExtrinsic")], submit(b"one")]
        with broadcast_counter.counted(0, self.node.server_port) as counter:
            answers = [self.send(counter, body)["answer"] for body in bodies]
            self.assertEqual(counter.sent, [hashed(b"one"), hashed(b"two"), hashed(b"one")])
        self.assertEqual(answers, [1, 2, 3, 4])
        self.assertEqual([json.loads(body) for body in self.node.seen], bodies)

    def test_a_broadcast_counts_also_when_the_node_gives_no_answer(self):
        with broadcast_counter.counted(0, 1) as counter:
            with self.assertRaises(urllib.error.HTTPError) as caught:
                self.send(counter, {"method": "author_submitExtrinsic", "params": ["0x00"]})
            caught.exception.close()
            self.assertEqual(len(counter.sent), 1)


class Driver(unittest.TestCase):
    def setUp(self):
        folder = TemporaryDirectory()
        self.addCleanup(folder.cleanup)
        self.path = Path(folder.name) / "record.json"
        self.run = RUN["Run"](self.path, COMMIT)
        self.chain = SimpleNamespace(node="http://n", hosts="http://h", counter=SimpleNamespace(sent=[]))
        self.build = SimpleNamespace(fixture=Path(folder.name), parameters=None, package=Path("p"),
                                     provider=None, chrome=None)

    def patched(self, **changes):
        rows = [row | {"other": 1} for row in chain("x", 2)]
        live = {"finalized_height": lambda _node: 5, "observe": lambda _node, after: {"transactions": rows}}
        ledger = lambda _name: nullcontext(self.chain)
        return patch.dict(RUN["LIVE"], live), patch.dict(SCOPE, ledger=ledger, **changes)

    def test_a_count_that_the_host_did_not_report_is_unconfirmed(self):
        count = RUN["count"]
        self.assertEqual(count({"a": {"b": 0}}, "a", "b"), 0)
        for report in ({}, {"a": {}}, {"a": None}, {"a": {"b": True}}, {"a": {"b": "0"}}, None):
            self.assertEqual(count(report, "a", "b"), "unconfirmed")
        race = {"privateCommits": 1, "cachedBroadcasts": 0, "cachedPrivateCommits": 0,
                "staleWriter": {"status": "refused"}}
        self.assertEqual(RUN["race_counts"](race)[0],
                         {"privateUpdates": 1, "staleWritesRefused": 1, "writesAfterRecovery": 0})
        for name in race:
            counts = RUN["race_counts"]({key: value for key, value in race.items() if key != name})[0]
            self.assertEqual(list(counts.values()).count("unconfirmed"), 1, name)

    def test_the_counter_and_the_node_supply_the_broadcasts_of_a_case(self):
        def host():
            self.chain.counter.sent += ["1", "2"]
            return {"privateUpdates": 1}, {}

        self.chain.counter.sent.append("of an earlier case")
        live, scope = self.patched()
        with live, scope, redirect_stderr(io.StringIO()):
            self.assertTrue(self.run.case("rust-restart", self.chain, host))
        case = json.loads(self.path.read_text())["cases"]["rust-restart"]
        self.assertEqual(case["counts"], {"broadcasts": 2, "privateUpdates": 1})
        self.assertEqual((case["sent"], case["finalized"], case["commit"]), (["1", "2"], chain("x", 2), COMMIT))

    def test_a_failed_app_case_leaves_the_others_running(self):
        def app_case(_build, _chain, host, lost):
            if host == "node" and not lost:
                raise RuntimeError("node signing failed")
            return {"privateUpdates": 1}, {}

        live, scope = self.patched(app_case=app_case)
        with live, scope, redirect_stderr(io.StringIO()):
            RUN["run_apps"](self.run, self.build)
        cases = json.loads(self.path.read_text())["cases"]
        self.assertEqual(list(cases), ["node-normal", "chrome-normal", "node-lost", "chrome-lost"])
        self.assertEqual({name for name, case in cases.items() if "failed" in case}, {"node-normal"})
        self.assertEqual(cases["node-normal"]["failed"], "RuntimeError: node signing failed")

    def test_a_node_that_does_not_start_fails_each_of_its_cases(self):
        def ledger(_name):
            raise RuntimeError("disposable node unavailable")

        with patch.dict(SCOPE, ledger=ledger), redirect_stderr(io.StringIO()):
            RUN["run_apps"](self.run, self.build)
        cases = self.run.record["cases"].values()
        self.assertEqual([case["failed"] for case in cases],
                         ["RuntimeError: disposable node unavailable"] * 4)

    def test_rust_chrome_and_the_race_give_one_recovery_record(self):
        approval = {"approval": {"declinedBroadcasts": 0}, "privateCommits": 1}
        race = {"privateCommits": 1, "cachedBroadcasts": 0, "cachedPrivateCommits": 0,
                "staleWriter": {"status": "refused"}}
        tools = {"bundle_identity": lambda _bundle: {}, "measure": lambda *_: {},
                 "rust_call": lambda *_: approval, "chrome_call": lambda *_: {"localnet": approval},
                 "worker_race": lambda *_: race, "combined": lambda *_: {"browserResult": {}}}
        live, scope = self.patched()
        with live, scope, patch.dict(RUN["RECORDER"], tools), redirect_stderr(io.StringIO()):
            RUN["run_recovery"](self.run, self.build)
        self.assertEqual(self.run.record["recovery"], {"browserResult": {"twoWorkers": race}})
        counts = [case["counts"] for case in self.run.record["cases"].values()]
        self.assertEqual([row["privateUpdates"] for row in counts], [1, 1, 1])
        self.assertEqual([row.get("submissionsAfterRefusal") for row in counts], [0, 0, None])

        def broken(*_arguments):
            raise ValueError("the Chrome run failed")

        self.run.record.pop("recovery")
        live, scope = self.patched()
        with live, scope, patch.dict(RUN["RECORDER"], tools | {"chrome_call": broken}), \
                redirect_stderr(io.StringIO()):
            RUN["run_recovery"](self.run, self.build)
        self.assertNotIn("recovery", self.run.record)


class Scripts(unittest.TestCase):
    def test_both_host_workers_count_their_refusals_and_commits(self):
        for name in ("sdk/node/tests/localnet-replay.mjs", "sdk/web/tests/transaction-replay.mjs"):
            source = (ROOT / name).read_text()
            self.assertEqual(re.findall(r"\+\+refused\.(\w+)", source), ["journal", "private"])
            self.assertIn("staleWritesRefused: refused.journal + refused.private", source)
            self.assertNotRegex(source, r"(?:staleWritesRefused|privateCommits):\s*[0-9]")

    def test_the_app_is_a_copy_of_the_compiler_output(self):
        script = (ROOT / "scripts/localnet/run-hosts.sh").read_text()
        self.assertIn('cp "$app/compiled/bindings/typescript/$client.ts"', script)
        self.assertNotRegex(script, r"docker|--name|secrets")


if __name__ == "__main__":
    unittest.main()
