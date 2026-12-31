"""Plant faults in a record of the hosted run, and count broadcasts of a stand-in node."""
from contextlib import nullcontext, redirect_stderr, redirect_stdout
from copy import deepcopy
import hashlib
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
import http.client
import io
import json
from pathlib import Path
import re
import runpy
import socket
import sys
from tempfile import TemporaryDirectory
import threading
import time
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


RECOVERY = CHECK["RECOVERY"]
RACE = "chrome-two-workers"


def sha(*words):
    return hashlib.sha256(" ".join(map(str, words)).encode()).hexdigest()


def package_files():
    return {path: sha(path) for path in CHECK["FILES"]} | {
        "node/noctium_node.node": sha("addon"), "web/noctium_witness_bg.wasm": RECOVERY_BUILD["browserWasmSha256"]}


RECOVERY_BUILD = json.loads(RECOVERY["RECORD"].read_bytes())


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
    receipts = {role: {field: row[column] for field, column in CHECK["RECEIPT"].items()}
                | {"event": row["event"].removeprefix("Contract"), "height": str(row["height"])}
                for role, row in zip(CHECK["RECEIPTS"], rows)}
    if name in CHECK["APP_CASES"]:
        host = name.split("-")[0]
        loaded = {path: value for path, value in package_files().items() if path in CHECK["LOADED"][host]}
        first = 2 if host == "node" else 1
        return entry | {"app": dict(APP_FILES), "seen": dict(CHECK["SEEN"][name]), "receipts": receipts,
                        "loaded": loaded, "privateRevisions": {"first": first, "second": first + 1}}
    if name == RACE:
        counts["storeRetries"] = 2
        worker = {"broadcasts": 0, "privateCommits": 0, "storeRetries": 1}
        return entry | {"workers": {"a": worker, "b": dict(worker)}, "receipts": receipts}
    return entry


def node_row(receipt):
    """Return the row that the node gives for a receipt."""
    same = ("transactionId", "contractAddress", "blockHash", "extrinsicHash", "extrinsicIndex")
    return {"event": f"Contract{receipt['event']}", "outcome": "TxApplied",
            "height": int(receipt["height"]), "stateBytes": receipt["contractStateBytes"],
            "stateSha256": receipt["contractStateSha256"], **{name: receipt[name] for name in same}}


def a_recovery(race_call):
    """Complete the retained record of a real recovery with the fields that were added after it."""
    record = json.loads(RECOVERY["RECORD"].read_bytes())
    rust, browser = record["rust"], record["browserResult"]
    localnet, states = browser["localnet"], RECOVERY["reference_states"]()
    approval = {"brokerDecision": "approve", "declinedDecision": "deny", "declinedBroadcasts": 0,
                "privateCommitsBeforeFinality": 0}
    record |= {"revision": COMMIT, "nodeTransactions": {
        host: {"deployment": node_row(half["deployment"]), "call": node_row(half["receipt"])}
        for host, half in (("rust", rust), ("browser", localnet))}}
    rust |= {"approval": approval, "verifierKeySha256": states["verifierKeySha256"], "approvalRequest": {
        "attemptId": sha("attempt"), "contractAddress": rust["receipt"]["contractAddress"]}}
    rust["recovery"]["journalReloadCount"] = 1
    call = localnet["receipt"]["transactionId"]
    localnet |= {"approval": dict(approval), "submittedSha256": call, "recoveredSha256": call,
                 "alteredStateRefusal": {"reason": "finalized-state-mismatch", "privateCommits": 0}}
    browser |= {name: states[name] for name in ("verifierKeySha256", "circuitSha256")}
    browser |= {"workerBeforeRestart": sha("before"), "workerAfterRestart": sha("after"), "twoWorkers": {
        "workerIds": ["a", "b"], "broadcasts": 1, "privateCommits": 1, "cachedBroadcasts": 0,
        "cachedPrivateCommits": 0, "sealedBeforeSha256": sha("sealed"), "sealedAfterSha256": sha("sealed"),
        "receiptId": race_call, "submittedSha256": race_call, "cachedSha256": race_call,
        "staleWriter": {"status": "refused", "reason": "stale-revision", "expectedRevision": "2",
                        "actualRevision": "3"}}}
    return record


def a_record():
    cases = {name: a_case(name) for name in CHECK["CASES"]}
    recovery = a_recovery(cases[RACE]["finalized"][1]["transactionId"])
    for name, host in (("rust-restart", "rust"), ("chrome-restart", "browser")):
        rows = [{field: row[field] for field in CHECK["ROW"]}
                for row in recovery["nodeTransactions"][host].values()]
        cases[name] |= {"finalized": rows, "sent": [row["extrinsicHash"] for row in rows]}
    build = {name: sha(name) for name in CHECK["BUILD"]}
    build |= {name: recovery[field] for field, name in CHECK["MEASURED"].items()}
    return {
        "commit": COMMIT, "programs": dict(CHECK["PROGRAMS"]), "countedBy": dict(CHECK["COUNTED_BY"]),
        "logs": {ledger: {"sent": [sent for name in names for sent in cases[name]["sent"]], "failures": []}
                 for ledger, names in CHECK["LEDGERS"].items()},
        "target": CHECK["target"](),
        "node": {**CHECK["published_node"](), "reported": "3.0.0-62d488e6"},
        "tools": {"chrome": recovery["browser"].split()[-1], "node": "24.14.1", "platform": "linux", "arch": "x64"},
        "build": build | {"packageFiles": package_files()},
        "app": {"compiled": sha("client"), "used": sha("client"), "files": dict(APP_FILES)},
        "cases": cases, "recovery": recovery}


def refusal(record, commit=COMMIT):
    """Return why the real check refuses a record, or None."""
    try:
        CHECK["check"](record, commit)
    except SystemExit as error:
        return str(error)
    return None


def replaced(value, old, new):
    """Return a copy in which one text is another one everywhere."""
    text = json.dumps(value)
    assert old in text
    return json.loads(text.replace(old, new))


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
            for count in expected:
                number = a_record()["cases"][name]["counts"][count]
                if (name, count) == (RACE, "storeRetries"):
                    continue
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
        self.assertEqual(tried, 5 * (4 * 6 + 2 * 4 + 4))

    def test_store_revisions_refuse_a_missing_or_double_update_despite_a_good_count(self):
        for name in CHECK["APP_CASES"]:
            for field in ("first", "second"):
                for change in (-1, 1, None, True):
                    record = a_record()
                    revisions = record["cases"][name]["privateRevisions"]
                    if change is None:
                        del revisions[field]
                    elif change is True:
                        revisions[field] = True
                    else:
                        revisions[field] += change
                    with self.subTest(case=name, field=field, change=change):
                        self.assertIn(f"{name}.privateRevisions.{field}", refusal(record))

    def test_each_host_must_load_its_package_files_from_the_archive(self):
        for name in CHECK["APP_CASES"]:
            for path in a_case(name)["loaded"]:
                for fault in ("missing", "edited", "other archive"):
                    record = a_record()
                    loaded = record["cases"][name]["loaded"]
                    if fault == "missing":
                        del loaded[path]
                    elif fault == "edited":
                        loaded[path] = sha("edited")
                    else:
                        record["build"]["packageFiles"][path] = sha("other archive")
                    with self.subTest(case=name, path=path, fault=fault):
                        self.assertRegex(refusal(record), r"(loaded|archive has another)")
            for path in ("web/absent.js", "node/proof.mjs", "../outside.js"):
                record = a_record()
                record["cases"][name]["loaded"][path] = sha(path)
                self.assertIn(f"{name}.loaded", refusal(record))
                record["build"]["packageFiles"][path] = sha(path)
                self.assertIsNotNone(refusal(record))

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
        for field in ("sent", "finalized", "receipts"):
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
                             goal: "target.ledger", call: "Rust call finalized"}.items():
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

    def test_the_recovery_names_every_field_of_the_counted_transactions(self):
        for name, host, half in (("rust-restart", "rust", lambda record: record["rust"]),
                                 ("chrome-restart", "browser",
                                  lambda record: record["browserResult"]["localnet"])):
            for role in ("deployment", "call"):
                row = a_record()["recovery"]["nodeTransactions"][host][role]
                for field in ("transactionId", "extrinsicHash", "contractAddress", "height"):
                    record = a_record()
                    if field == "height":
                        for receipt in (half(record["recovery"])[role.replace("call", "receipt")],):
                            receipt["height"] = str(row["height"] + 1)
                        record["recovery"]["nodeTransactions"][host][role]["height"] += 1
                    else:
                        record["recovery"] = replaced(record["recovery"], row[field], sha("other", field))
                    with self.subTest(case=name, role=role, field=field):
                        self.assertIsNone(RECOVERY["check"](record["recovery"]))
                        self.assertIn(f"{name}: the recovery has another {field}", refusal(record))
        record = a_record()
        call = record["cases"][RACE]["finalized"][1]["transactionId"]
        record["recovery"] = replaced(record["recovery"], call, sha("other call"))
        self.assertIn(f"{RACE}: the recovery names another call", refusal(record))

    def test_a_recovery_of_another_commit_build_browser_or_value_is_refused(self):
        record = a_record()
        record["recovery"]["revision"] = OTHER
        self.assertIn("the recovery is of another commit", refusal(record))
        for name in ("manifest", "plan", "provider", "wasm"):
            record = a_record()
            record["build"][name] = sha("another build")
            self.assertIn(f"the recovery used another {name}", refusal(record))
        record = a_record()
        record["tools"]["chrome"] = "148.0.0.2"
        self.assertIn("the recovery used another Chrome", refusal(record))
        for part in ((), ("rust",)):
            record = a_record()
            holder = record["recovery"][part[0]] if part else record["recovery"]
            holder["compilerDigest"] = "0" * 64
            self.assertEqual(refusal(record), "host run: recovery: the record has another compiler")
        record = a_record()
        record["recovery"]["rust"] |= {"sourceResult": "15", "privateValue": "15"}
        record["recovery"]["browserResult"]["result"] = 15
        self.assertEqual(refusal(record), "host run: recovery: the record has another private result")

    def test_a_lost_answer_leaves_an_uncertain_call_and_a_normal_one_a_committed_call(self):
        for host in ("node", "chrome"):
            for mode, phase, lost in (("normal", "Committed", False), ("lost", "Uncertain", True)):
                self.assertEqual(CHECK["SEEN"][f"{host}-{mode}"], {
                    "host": host, "phaseAtRestart": phase, "restarted": True, "lostStoreAnswerRecovered": lost})

    def test_a_worker_that_ran_or_saw_another_case_is_refused(self):
        for name in CHECK["APP_CASES"]:
            host, mode = name.split("-")
            other_host = {"node": "chrome", "chrome": "node"}[host]
            other_mode = {"normal": "lost", "lost": "normal"}[mode]
            for other, field in ((f"{other_host}-{mode}", "host"), (f"{host}-{other_mode}", "phaseAtRestart")):
                record = a_record()
                record["cases"][name]["seen"] = dict(CHECK["SEEN"][other])
                self.assertEqual(refusal(record), f"host run: {name}: the worker reported another {field}")
            for field, value in CHECK["SEEN"][name].items():
                for bad in (None, int(value) if type(value) is bool else "other"):
                    record = a_record()
                    record["cases"][name]["seen"][field] = bad
                    self.assertIn(f"{name}: the worker reported another {field}", refusal(record))

    def test_a_receipt_of_the_host_that_the_node_does_not_have_is_refused(self):
        for name in (*CHECK["APP_CASES"], RACE):
            for role in a_record()["cases"][name]["receipts"]:
                for field, column in CHECK["RECEIPT"].items():
                    record = a_record()
                    record["cases"][name]["receipts"][role][field] = "other"
                    with self.subTest(case=name, role=role, field=field):
                        self.assertEqual(refusal(record), f"host run: {name}: the {role} has another "
                                         f"{field if field != 'contractStateSha256' else column} on the node")
            record = a_record()
            del record["cases"][name]["receipts"]["call"]
            self.assertIn(f"{name}: the host gave other receipts", refusal(record))

    def test_both_workers_count_and_their_sum_is_the_count_of_the_case(self):
        for worker in ("a", "b"):
            record = a_record()
            del record["cases"][RACE]["workers"][worker]
            self.assertIn(f"{RACE}.workers.{worker} is missing", refusal(record))
            for field in CHECK["WORKER"]:
                record = a_record()
                record["cases"][RACE]["workers"][worker][field] += 1
                self.assertIn("not the sum of both workers", refusal(record))
        record = a_record()
        record["cases"][RACE]["counts"]["storeRetries"] = 0
        self.assertIn(f"{RACE}.storeRetries is no whole number from 1", refusal(record))

    def test_a_late_or_foreign_send_or_a_failed_counter_is_refused(self):
        for ledger in CHECK["LEDGERS"]:
            record = a_record()
            record["logs"][ledger]["sent"].append(sha("late"))
            self.assertEqual(refusal(record), f"host run: the counter of {ledger} noted a broadcast "
                             "that belongs to no case")
            record = a_record()
            record["logs"][ledger]["failures"].append("the node gave no answer")
            self.assertIn(f"the counter of {ledger} failed", refusal(record))
            record = a_record()
            del record["logs"][ledger]
            self.assertIn("not the log of every counter", refusal(record))

    def test_the_record_and_the_table_say_which_program_ran_and_who_counted(self):
        with redirect_stdout(io.StringIO()) as output:
            CHECK["report"](a_record())
        text = output.getvalue()
        self.assertIn("| our Rust host, not the generated app | 2 |", text)
        self.assertEqual(text.count("| the generated app | 3 |"), 4)
        self.assertIn("It does not run the generated app.", text)
        self.assertIn("| Who counted | | the counter outside the hosts |", text)
        self.assertIn("| the difference between private store revisions |", text)
        for field, name, other in (("programs", "rust-restart", "the generated app"),
                                   ("countedBy", "privateUpdates", CHECK["OUTSIDE"]),
                                   ("countedBy", "broadcasts", CHECK["ITSELF"])):
            record = a_record()
            record[field][name] = other
            self.assertEqual(refusal(record), f"record.{field}.{name} has another text")

    def test_the_real_recovery_check_is_asked(self):
        record = a_record()
        del record["recovery"]["nodeTransactions"]
        self.assertEqual(refusal(record), "host run: recovery: the record has no nodeTransactions")


class StandInNode(BaseHTTPRequestHandler):
    def log_message(self, *_arguments):
        pass

    def do_POST(self):
        body = self.rfile.read(int(self.headers["Content-Length"]))
        self.server.seen.append(body)
        self.server.taken.set()
        self.server.answer.wait(10)
        if self.server.hang_up:
            self.connection.shutdown(socket.SHUT_RDWR)
            self.close_connection = True
            return
        self.send_response(self.server.status)
        self.end_headers()
        self.wfile.write(b'{"answer": ' + str(len(self.server.seen)).encode() + b"}")


def submit(data, method="author_submitExtrinsic"):
    return {"id": 7, "method": method, "params": ["0x" + data.hex()]}


class Counting(unittest.TestCase):
    def setUp(self):
        self.node = ThreadingHTTPServer(("127.0.0.1", 0), StandInNode)
        self.node.seen, self.node.hang_up, self.node.status = [], False, 200
        self.node.taken, self.node.answer = threading.Event(), threading.Event()
        self.node.answer.set()
        self.addCleanup(self.node.server_close)
        threading.Thread(target=self.node.serve_forever, args=(0.05,), daemon=True).start()
        self.addCleanup(self.node.shutdown)

    def send(self, counter, body):
        request = urllib.request.Request(f"http://127.0.0.1:{counter.server_port}", json.dumps(body).encode())
        with urllib.request.urlopen(request, timeout=10) as answer:
            return json.load(answer)

    def raw(self, counter, text):
        """Send exact bytes and return the status and the body of the answer."""
        with socket.create_connection(("127.0.0.1", counter.server_port), timeout=10) as host:
            host.sendall(text)
            answer = http.client.HTTPResponse(host)
            answer.begin()
            return answer.status, answer.read().decode()

    def test_only_sent_transactions_count_and_every_request_reaches_the_node(self):
        first = "d01c06cb09606bc4b2cedf4266a3a20e1e636b467cb77a9dbed595094e02ea46"
        second = "7a52b251a3428a1b64967851157047d22919cc610c6b138e98a25280b1534b21"
        read = {"method": "chain_getBlockHash", "params": [0]}
        bodies = [read, submit(b"one"), [read, submit(b"two", "author_submitAndWatchExtrinsic")], submit(b"one")]
        with broadcast_counter.counted(0, self.node.server_port) as counter:
            answers = [self.send(counter, body)["answer"] for body in bodies]
            self.assertEqual(counter.log(), {"sent": [first, second, first], "failures": []})
        self.assertEqual(answers, [1, 2, 3, 4])
        self.assertEqual([json.loads(body) for body in self.node.seen], bodies)

    def test_the_status_and_the_body_of_the_node_reach_the_host(self):
        self.node.status = 429
        with broadcast_counter.counted(0, self.node.server_port) as counter:
            with self.assertRaises(urllib.error.HTTPError) as caught:
                self.send(counter, submit(b"one"))
            with caught.exception as answer:
                self.assertEqual((answer.code, json.load(answer)), (429, {"answer": 1}))

    def test_a_node_that_hangs_up_after_it_took_the_call_fails_the_case(self):
        self.node.hang_up = True
        with broadcast_counter.counted(0, self.node.server_port) as counter:
            answer = self.send(counter, submit(b"one"))
            batch = self.send(counter, [submit(b"two")])
        self.assertEqual([json.loads(body) for body in self.node.seen], [submit(b"one")])
        error = {"code": -32099, "message": broadcast_counter.BROKEN}
        self.assertEqual(answer, {"jsonrpc": "2.0", "id": 7, "error": error})
        self.assertEqual(batch, [answer])
        self.assertEqual(len(counter.sent), 2)
        self.assertEqual(counter.failures, ["the node gave no answer to the counter: RemoteDisconnected"])

    def test_a_node_that_cannot_be_reached_fails_the_case(self):
        with broadcast_counter.counted(0, 1) as counter:
            self.assertIn("error", self.send(counter, submit(b"one")))
        self.assertEqual(counter.failures, ["the node gave no answer to the counter: ConnectionRefusedError"])

    def test_a_request_that_cannot_be_counted_is_refused_and_fails_the_case(self):
        head = b"POST / HTTP/1.1\r\nHost: x\r\n"
        chunked = head + b"Transfer-Encoding: chunked\r\n\r\n2\r\n{}\r\n0\r\n\r\n"
        both = head + b"Content-Length: 2\r\nTransfer-Encoding: chunked\r\n\r\n{}"
        for text, status, reason in (
                (chunked, 411, broadcast_counter.FRAMING), (both, 411, broadcast_counter.FRAMING),
                (head + b"\r\n", 411, broadcast_counter.FRAMING),
                (head + b"Content-Length: -1\r\n\r\n", 411, broadcast_counter.FRAMING),
                (head + b"Content-Length: 1\r\n\r\n{", 400, broadcast_counter.UNREADABLE),
                (head + b"Content-Length: 2\r\n\r\n{}", 400, broadcast_counter.UNREADABLE)):
            with self.subTest(text=text), broadcast_counter.counted(0, self.node.server_port) as counter:
                found, body = self.raw(counter, text)
                self.assertEqual(found, status)
                self.assertIn(reason, body)
                self.assertEqual(counter.log(), {"sent": [], "failures": [reason]})
        self.assertEqual(self.node.seen, [])

    def test_the_end_of_a_case_waits_for_an_open_request(self):
        self.node.answer.clear()
        with broadcast_counter.counted(0, self.node.server_port) as counter:
            host = threading.Thread(target=self.send, args=(counter, submit(b"one")))
            host.start()
            self.assertTrue(self.node.taken.wait(10))
            release = threading.Timer(0.3, self.node.answer.set)
            release.start()
            started = time.monotonic()
            counter.drain()
            self.assertGreater(time.monotonic() - started, 0.2)
            self.assertEqual((counter.open_requests, counter.failures), (0, []))
            host.join()
            self.node.answer.clear()
            self.node.taken.clear()
            late = threading.Thread(target=self.send, args=(counter, submit(b"two")))
            late.start()
            self.assertTrue(self.node.taken.wait(10))
            counter.patience = 0.1
            counter.drain()
            self.assertEqual(counter.failures, ["a request was still open after the case"])
            self.node.answer.set()
            late.join()

    def test_no_request_reaches_the_node_after_the_end(self):
        with broadcast_counter.counted(0, self.node.server_port) as counter:
            counter.drain(end=True)
            counter.patience = 0.1
            with self.assertRaises(urllib.error.HTTPError) as caught:
                self.send(counter, submit(b"late"))
            with caught.exception as answer:
                self.assertEqual(answer.code, 503)
        self.assertEqual((self.node.seen, counter.sent), ([], []))


def a_race_report():
    """Return a page report in which the two workers counted different numbers."""
    receipts = a_case(RACE)["receipts"]
    return {"casCreated": 1, "staleWriter": {"status": "refused"}, "deployment": receipts["deployment"],
            "receipt": receipts["call"], "workerCounts": {
                "a": {"broadcasts": 0, "privateCommits": 0, "storeRetries": 1},
                "b": {"broadcasts": 0, "privateCommits": 1, "storeRetries": 2}}}


class Driver(unittest.TestCase):
    def setUp(self):
        folder = TemporaryDirectory()
        self.addCleanup(folder.cleanup)
        self.path = Path(folder.name) / "record.json"
        self.run = RUN["Run"](self.path, COMMIT)
        self.chain = SimpleNamespace(node="http://n", hosts="http://h", counter=broadcast_counter.Counter(0, 1))
        self.addCleanup(self.chain.counter.server_close)
        self.build = SimpleNamespace(fixture=Path(folder.name), parameters=None, package=Path("p"),
                                     provider=None, chrome=None)

    def patched(self, **changes):
        rows = [row | {"other": 1} for row in chain("x", 2)]
        live = {"finalized_height": lambda _node: 5, "observe": lambda _node, after: {"transactions": rows}}
        ledger = lambda _run, _name: nullcontext(self.chain)
        return patch.dict(RUN["LIVE"], live), patch.dict(SCOPE, ledger=ledger, **changes)

    def test_a_count_that_the_host_did_not_report_is_unconfirmed(self):
        count = RUN["count"]
        self.assertEqual(count({"a": {"b": 0}}, "a", "b"), 0)
        for report in ({}, {"a": {}}, {"a": None}, {"a": {"b": True}}, {"a": {"b": "0"}}, None):
            self.assertEqual(count(report, "a", "b"), "unconfirmed")
        race = a_race_report()
        self.assertEqual(RUN["race_counts"](race), (
            {"privateUpdates": 1, "staleWritesRefused": 1, "storeRetries": 3, "writesAfterRecovery": 1},
            {"workers": race["workerCounts"], "receipts": a_case(RACE)["receipts"]}))
        for name in ("casCreated", "staleWriter"):
            counts = RUN["race_counts"]({key: value for key, value in race.items() if key != name})[0]
            self.assertEqual(list(counts.values()).count("unconfirmed"), 1, name)
        for worker in ("a", "b"):
            for name, lost in (("broadcasts", {"writesAfterRecovery"}), ("storeRetries", {"storeRetries"}),
                               ("privateCommits", {"writesAfterRecovery"}),
                               (None, {"storeRetries", "writesAfterRecovery"})):
                report = a_race_report()
                if name:
                    del report["workerCounts"][worker][name]
                else:
                    del report["workerCounts"][worker]
                counts = RUN["race_counts"](report)[0]
                self.assertEqual({key for key, value in counts.items() if value == "unconfirmed"}, lost)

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

    def test_a_failure_of_the_counter_fails_the_case_also_when_the_host_did_not_see_it(self):
        def quiet():
            self.chain.counter.fail("the node gave no answer")
            return {"privateUpdates": 1}, {}

        def loud():
            self.chain.counter.fail("the node gave no answer")
            raise RuntimeError("the host lost an answer")

        self.chain.counter.fail("of an earlier case")
        live, scope = self.patched()
        with live, scope, redirect_stderr(io.StringIO()):
            for host in (quiet, loud):
                self.assertFalse(self.run.case("rust-restart", self.chain, host))
                self.assertEqual(self.run.record["cases"]["rust-restart"]["failed"],
                                 "ConnectionError: the node gave no answer")

    def test_a_send_that_is_still_open_when_the_host_ends_belongs_to_the_case(self):
        counter = self.chain.counter

        def host():
            self.assertTrue(counter.enter())
            threading.Timer(0.2, lambda: (counter.note(["late"]), counter.leave())).start()
            return {}, {}

        live, scope = self.patched()
        with live, scope, redirect_stderr(io.StringIO()):
            self.assertTrue(self.run.case("rust-restart", self.chain, host))
        self.assertEqual(self.run.record["cases"]["rust-restart"]["sent"], ["late"])

    def test_the_whole_log_of_a_counter_is_kept_also_after_a_failure(self):
        with self.assertRaisesRegex(RuntimeError, "^stop$"), RUN["logged"](self.run, "recovery", 0, 1) as counter:
            counter.note(["1"])
            counter.fail("broken")
            raise RuntimeError("stop")
        self.assertEqual(json.loads(self.path.read_text())["logs"],
                         {"recovery": {"sent": ["1"], "failures": ["broken"]}})

    def test_second_updates_count_only_changes_in_the_store(self):
        for first in (1, 2):
            for delta in (0, 1, 2):
                revisions = {"first": first, "second": first + delta}
                self.assertEqual(RUN["second_updates"](revisions), delta)
        for revisions in (None, {}, {"first": 1}, {"second": 2}, {"first": True, "second": 2}):
            self.assertEqual(RUN["second_updates"](revisions), "unconfirmed")

    def test_chrome_counts_only_loaded_resources_and_hashes_the_served_bytes(self):
        web = self.build.web = self.build.fixture
        package = web / "node_modules/@noctium/sdk/web"
        package.mkdir(parents=True)
        self.build.chrome = None
        adapter = package / "transaction.mjs"
        adapter.write_text("served")
        (package / "unused.js").write_text("unused")
        (web / "noctium_witness_bg.wasm").write_text("binary")
        report = {"packageResources": ["/node_modules/@noctium/sdk/web/transaction.mjs", "/noctium_witness_bg.wasm"]}
        with patch.dict(SCOPE, replay=lambda _: report):
            result = RUN["chrome_host"](self.build, self.chain, False)
        self.assertEqual(dict(result["packageLoads"]), {"web/transaction.mjs": sha("served"),
                                                       "web/noctium_witness_bg.wasm": sha("binary")})

        def changed(_):
            adapter.write_text("different")
            return report

        with patch.dict(SCOPE, replay=changed), self.assertRaisesRegex(ValueError, "served package files changed"):
            RUN["chrome_host"](self.build, self.chain, True)

    def test_package_loads_refuse_different_bytes_on_retry(self):
        seen = [("module.js", sha("first"))]
        self.assertEqual(RUN["package_loads"](seen * 2), dict(seen))
        with self.assertRaisesRegex(ValueError, "changed between loads"):
            RUN["package_loads"]([*seen, ("module.js", sha("second"))])

    def test_an_app_case_keeps_what_its_worker_saw(self):
        receipts = a_case("node-lost")["receipts"]
        full = {role: receipt | {"blockHash": "x"} for role, receipt in receipts.items()}
        report = {"finality": {name: full[name] for name in ("deployment", "call")},
                  "followupReceipt": full["secondCall"], "declinedBroadcasts": 0, "privateCommits": 1,
                  "storeRetries": 2, "staleWritesRefused": 3, "phaseAtRestart": "Uncertain",
                  "lostPrivateCommitAcknowledgementRecovered": True}
        finality = {"capture_start": lambda _node: 0, "validate": lambda pair: pair,
                    "verify_continuation": lambda *_, **_options: None}
        self.build.web, self.build.auditor = Path("w"), None
        self.build.manifest = self.build.plan = ""
        for host, own in (("node", {"host": "node", "recoveredInFreshProcess": True}),
                          ("browser", {"host": "chrome", "workerRestarted": True})):
            case = a_case(f"{own['host']}-lost")
            report.update(privateRevisions=case["privateRevisions"], packageLoads=list(case["loaded"].items()))
            found = lambda *_, own=own: report | own
            with patch.dict(RUN["FINALITY"], finality), patch.dict(
                    SCOPE, node_host=found, chrome_host=found, host_height=lambda *_: None,
                    app_files=lambda _web: APP_FILES):
                counts, details = RUN["app_case"](self.build, self.chain, host, True)
            self.assertEqual(counts, {name: CHECK["APP"][name] for name in counts})
            self.assertEqual(counts["secondPrivateUpdates"], 1)
            self.assertEqual(details, {"app": APP_FILES, "receipts": receipts, "loaded": case["loaded"],
                                       "privateRevisions": case["privateRevisions"],
                                       "seen": CHECK["SEEN"][f"{own['host']}-lost"]})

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
        def ledger(_run, _name):
            raise RuntimeError("disposable node unavailable")

        with patch.dict(SCOPE, ledger=ledger), redirect_stderr(io.StringIO()):
            RUN["run_apps"](self.run, self.build)
        cases = self.run.record["cases"].values()
        self.assertEqual([case["failed"] for case in cases],
                         ["RuntimeError: disposable node unavailable"] * 4)

    def test_rust_chrome_and_the_race_give_one_recovery_record(self):
        approval = {"approval": {"declinedBroadcasts": 0}, "privateCommits": 1, "storeRetries": 1}
        race = {"kept": "race"}
        tools = {"bundle_identity": lambda _bundle: {}, "measure": lambda *_: {},
                 "rust_call": lambda *_: approval, "chrome_call": lambda *_: {"localnet": approval},
                 "race_report": lambda *_: a_race_report(), "race_record": lambda _report: race,
                  "combined": lambda *_: {"browserResult": {}}}
        live, scope = self.patched()
        with live, scope, patch.dict(RUN["RECORDER"], tools), redirect_stderr(io.StringIO()):
            RUN["run_recovery"](self.run, self.build)
        self.assertEqual(self.run.record["recovery"], {"browserResult": {"twoWorkers": race}})
        counts = [case["counts"] for case in self.run.record["cases"].values()]
        self.assertEqual([row["privateUpdates"] for row in counts], [1, 1, 1])
        self.assertEqual([row["storeRetries"] for row in counts], [1, 1, 3])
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
            self.assertEqual(source.count("++storeRetries"), 1)
            self.assertRegex(source, r"progress\.interrupted\(storeAgain\([\s\S]+= await storeAgain\(")
            self.assertIn("staleWritesRefused: refused.journal + refused.private", source)
            self.assertNotRegex(source, r"(?:staleWritesRefused|privateCommits|storeRetries|phaseAtRestart):\s*[0-9]")

    def test_both_workers_report_the_phase_of_their_own_journal_before_they_change_it(self):
        node = (ROOT / "sdk/node/tests/localnet-replay.mjs").read_text()
        chrome = (ROOT / "sdk/web/tests/transaction-replay.mjs").read_text()
        for source, start, read, report, first_change in (
                (node, "async function runRecovery(",
                 "const journalPath = join(localnetConfig.journalDirectory, 'state.json');\n"
                 "  const phaseAtRestart = journalPhase(journalPath, identity.attemptId);",
                 "host: process.release.name, phaseAtRestart, storeRetries,", "Localnet.open("),
                (chrome, "async function resume(", 'const found = await journal.read("attempt/" + attemptId)',
                 "phaseAtRestart: found?.phase,", "journal.checkStalePrivateRevision(")):
            body = source.split(start)[1].split("\n}\n")[0]
            with self.subTest(worker=start):
                self.assertEqual((body.count(read), body.count(report)), (1, 1))
                self.assertLess(body.index(read), body.index(first_change))
                self.assertNotRegex(source, r"phaseAtRestart = (?!journalPhase\()")

    def test_the_app_is_a_copy_of_the_compiler_output(self):
        script = (ROOT / "scripts/localnet/run-hosts.sh").read_text()
        self.assertIn('cp "$app/compiled/bindings/typescript/$client.ts"', script)
        self.assertNotRegex(script, r"docker|--name|secrets")


if __name__ == "__main__":
    unittest.main()
