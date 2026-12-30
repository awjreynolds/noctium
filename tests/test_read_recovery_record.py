import copy
import json
from pathlib import Path
import runpy
import shutil
from tempfile import TemporaryDirectory
import unittest

from record_faults import accepted_changes

EVERY_PULL_REQUEST = True
ROOT = Path(__file__).resolve().parents[1]
SCRIPT = ROOT / "scripts/localnet/read-recovery-record.py"
READER = runpy.run_path(str(SCRIPT))
RECORD = json.loads((ROOT / READER["RECORD"]).read_text())
REFS = READER["read_reference"](ROOT, ROOT / READER["MANIFEST"])
UNREAD = {
    "qualification", "revision", "limits", "browser", "environment", "environment.system",
    "environment.version", "environment.architecture", "environment.chrome", "browserWasmSha256",
    "providerSha256", "rust.maxDust", "rust.privateRevision", "rust.witnessControlSha256",
    "rust.providerCalls", *(f"rust.providerCalls.{index}" for index in range(5)),
    "browserResult.callbacks", "browserResult.proofMs", "browserResult.publicIntentBytes",
    "browserResult.localnet.maxDust",
}
DECLARATIONS = {
    "rust.approvalDenied", "rust.privateCommitAfterFinality", "rust.recovery.journalReloaded",
    "browserResult.passed", "browserResult.workerRestarted",
    *(f"browserResult.localnet.{name}" for name in (
        "approvalDenied", "alteredStateRefused", "pendingBeforeRestart", "recoveredWithoutReproof",
        "exactState")),
}


def verdicts(record, reader=READER):
    return {k: v[0] for k, v in reader["read"](record, REFS).items()}


def nodes(value, prefix=()):
    """Paths include every object field and list entry, even containers."""
    if isinstance(value, dict):
        entries = value.items()
    elif isinstance(value, list):
        entries = enumerate(value)
    else:
        return
    for key, child in entries:
        path = prefix + (key,)
        yield path
        yield from nodes(child, path)


def mutations(record):
    for path in nodes(record):
        name = ".".join(map(str, path))
        for action in ("change", "remove", "add"):
            altered = copy.deepcopy(record)
            target = altered
            for key in path[:-1]:
                target = target[key]
            key = path[-1]
            if action == "change":
                target[key] = {"fault": "changed"}
            elif action == "remove":
                del target[key]
            elif isinstance(target, list):
                target.insert(key + 1, {"fault": "added"})
            else:
                target["unexpected_" + key] = {"fault": "added"}
            yield action, name, altered


def mutation_totals():
    good = verdicts(RECORD)
    changed, unchanged = [], []
    for action, name, altered in mutations(RECORD):
        item = action + " " + name
        target = changed if verdicts(altered) != good else unchanged
        target.append(item)
    return changed, unchanged


def mutant(old, new):
    source = SCRIPT.read_text()
    if source.count(old) != 1:
        raise AssertionError("source mutation not unique")
    namespace = {"__file__": str(SCRIPT), "__name__": "planted_fault"}
    exec(compile(source.replace(old, new), str(SCRIPT), "exec"), namespace)
    return namespace


def complete_parts():
    """The fields that a record needs beside the old ones, so that every demand is shown."""
    hosts = {"rust": RECORD["rust"], "browser": RECORD["browserResult"]["localnet"]}
    same = ("height", "transactionId", "contractAddress", "blockHash", "extrinsicHash", "extrinsicIndex")
    call = hosts["browser"]["receipt"]["transactionId"]
    approval = {"brokerDecision": "approve", "declinedDecision": "deny", "declinedBroadcasts": 0,
                "privateCommitsBeforeFinality": 0}
    return {
        "nodeTransactions": {host: {phase: {
            **{name: report[row][name] for name in same}, "event": event, "outcome": "TxApplied",
            "stateSha256": report[row]["contractStateSha256"],
            "stateBytes": report[row]["contractStateBytes"],
        } for phase, row, event in (("deployment", "deployment", "ContractDeploy"),
                                    ("call", "receipt", "ContractCall"))}
            for host, report in hosts.items()},
        "rust": {"verifierKeySha256": REFS["key"], "approval": approval,
                 "approvalRequest": {"attemptId": "c" * 64,
                                     "contractAddress": hosts["rust"]["receipt"]["contractAddress"]},
                 "recovery": {"journalReloadCount": 1}},
        "browserResult": {
            "verifierKeySha256": REFS["key"], "circuitSha256": REFS["circuit"],
            "workerBeforeRestart": "first", "workerAfterRestart": "second",
            "localnet": {"approval": approval, "submittedSha256": call, "recoveredSha256": call,
                         "alteredStateRefusal": {"reason": "finalized-state-mismatch", "privateCommits": 0}},
            "twoWorkers": {"workerIds": ["one", "two"], "broadcasts": 1, "privateCommits": 1,
                           "sealedBeforeSha256": "d" * 64, "sealedAfterSha256": "d" * 64,
                           "staleWriter": {"status": "refused", "reason": "stale-revision",
                                           "expectedRevision": "r1", "actualRevision": "r2"},
                           "submittedSha256": call, "cachedSha256": call,
                           "cachedBroadcasts": 0, "cachedPrivateCommits": 0}},
    }


def joined(old, new):
    if not isinstance(old, dict) or not isinstance(new, dict):
        return new
    return {**old, **{name: joined(old.get(name), value) for name, value in new.items()}}


class RecoveryReaderTests(unittest.TestCase):
    def test_old_record(self):
        result = verdicts(RECORD)
        self.assertNotIn("contradicted", result.values())
        self.assertEqual(result["circuit size from bundle"], "shown")
        self.assertEqual(result["Rust recovered transaction"], "shown")
        self.assertEqual(result["two workers one broadcast"], "unconfirmed")
        self.assertEqual(result["Rust approval request identifies attempt and contract"], "unconfirmed")
        self.assertEqual(result["nodeTransactions.rust.call outcome"], "unconfirmed")
        self.assertEqual(result["matching host call states"], "shown")
        self.assertEqual(result["declaration only: browserResult.passed"], "unconfirmed")

    def test_state_and_key_bytes(self):
        fixtures = ROOT / READER["FIXTURES"]
        self.assertEqual(REFS["states"]["deployment"][2], 0)
        self.assertEqual(REFS["states"]["call"][2], 14)
        self.assertEqual(READER["scalar_cell"]((fixtures / "second-call.bin").read_bytes()), 18)
        key = READER["state_verifier_key"]((fixtures / "deployment.bin").read_bytes())
        self.assertEqual(READER["digest"](key), REFS["key"])
        self.assertEqual(READER["verifier_k"](key), 9)
        bad = bytearray(key)
        bad[59] = 8
        with self.assertRaisesRegex(ValueError, "circuit size mismatch"):
            READER["verifier_k"](bytes(bad))
        with self.assertRaisesRegex(ValueError, "truncated state"):
            READER["scalar_cell"]((fixtures / "deployment.bin").read_bytes()[:-1])

    def test_missing_field(self):
        altered = copy.deepcopy(RECORD)
        del altered["k"]
        self.assertEqual(verdicts(altered)["circuit size from bundle"], "unconfirmed")

    def test_two_broadcasts(self):
        altered = copy.deepcopy(RECORD)
        altered["browserResult"]["twoWorkers"] = {"broadcasts": 2}
        self.assertEqual(verdicts(altered)["two workers one broadcast"], "contradicted")
        altered["browserResult"]["twoWorkers"]["broadcasts"] = 1
        self.assertEqual(verdicts(altered)["two workers one broadcast"], "shown")

    def test_state_cross_host(self):
        altered = copy.deepcopy(RECORD)
        altered["nodeStates"]["browser"]["call"]["sha256"] = "a" * 64
        self.assertEqual(verdicts(altered)["matching host call states"], "contradicted")

    def test_equal_addresses(self):
        altered = copy.deepcopy(RECORD)
        for phase in ("deployment", "receipt"):
            altered["browserResult"]["localnet"][phase]["contractAddress"] = RECORD["rust"][phase]["contractAddress"]
        self.assertEqual(verdicts(altered)["separate host contracts"], "contradicted")

    def test_node_rows_new_record(self):
        altered = copy.deepcopy(RECORD)
        row = altered["rust"]["receipt"]
        altered["nodeTransactions"] = {"rust": {"call": {
            **{k: row[k] for k in ("height", "transactionId", "contractAddress", "blockHash",
                                    "extrinsicHash", "extrinsicIndex")},
            "event": "ContractCall", "outcome": "TxApplied",
            "stateSha256": row["contractStateSha256"], "stateBytes": row["contractStateBytes"],
        }}}
        self.assertEqual(verdicts(altered)["nodeTransactions.rust.call outcome"], "shown")
        altered["nodeTransactions"]["rust"]["call"]["stateSha256"] = "b" * 64
        self.assertEqual(verdicts(altered)["nodeTransactions.rust.call state digest matches receipt"], "contradicted")

    def test_every_field_change_remove_add(self):
        changed, unchanged = mutation_totals()
        self.assertEqual(len(changed) + len(unchanged), 3 * len(list(nodes(RECORD))))
        names = [".".join(map(str, path)) for path in nodes(RECORD)]
        self.assertEqual({item for item in unchanged if not item.startswith("add ")},
                         {f"{action} {name}" for name in UNREAD for action in ("change", "remove")}
                         | {f"remove {name}" for name in DECLARATIONS})
        self.assertEqual({item for item in unchanged if item.startswith("add ")},
                         {f"add {name}" for name in names})

    def test_a_small_change_of_a_value_is_noticed_or_listed(self):
        good = verdicts(RECORD)
        accepted = accepted_changes(RECORD, lambda record: verdicts(record) == good)
        changed = {".".join(map(str, path)) for kind, path in accepted if kind == "changed"}
        self.assertEqual(changed - UNREAD, {f"{row}.extrinsicIndex" for row in (
            "rust.deployment", "rust.receipt", "browserResult.localnet.deployment",
            "browserResult.localnet.receipt")})

    def test_a_complete_record_passes_and_each_new_field_counts(self):
        def status(parts):
            return READER["status"](READER["read"](joined(RECORD, parts), REFS))

        self.assertEqual(status(complete_parts()), 0)
        self.assertEqual(status({}), 2)
        self.assertEqual(status(joined(complete_parts(), {"browserResult": {"passed": False}})), 1)
        accepted = {(kind, ".".join(map(str, path)))
                    for kind, path in accepted_changes(complete_parts(), lambda parts: status(parts) == 0)
                    if kind != "unknown"}
        self.assertEqual(accepted, {("changed", name) for name in (
            "browserResult.workerBeforeRestart", "browserResult.workerAfterRestart",
            "browserResult.twoWorkers.workerIds.0", "browserResult.twoWorkers.workerIds.1",
            "browserResult.twoWorkers.staleWriter.expectedRevision",
            "browserResult.twoWorkers.staleWriter.actualRevision",
        )})

    def test_a_changed_state_file_is_refused(self):
        with TemporaryDirectory() as directory:
            root = Path(directory)
            shutil.copytree(ROOT / READER["FIXTURES"], root / READER["FIXTURES"])
            path = root / READER["FIXTURES"] / "call.bin"
            path.write_bytes(path.read_bytes()[:-1] + b"x")
            with self.assertRaisesRegex(ValueError, "fixture digest or bytes mismatch: call"):
                READER["read_reference"](root, ROOT / READER["MANIFEST"])

    def test_a_key_that_stands_twice_is_refused(self):
        with self.assertRaisesRegex(ValueError, "k stands twice"):
            json.loads('{"k": 8, "k": 9}', object_pairs_hook=READER["unique"])

    def test_planted_missing_as_shown(self):
        planted = mutant('results[name] = ("unconfirmed", "missing: " + ", ".join(missing))',
                         'results[name] = ("shown", "missing: " + ", ".join(missing))')
        altered = copy.deepcopy(RECORD)
        del altered["k"]
        self.assertNotEqual(verdicts(altered, planted)["circuit size from bundle"], "unconfirmed")

    def test_planted_accept_two_broadcasts(self):
        planted = mutant('equals("two workers one broadcast", p + ".broadcasts", 1)',
                         'equals("two workers one broadcast", p + ".broadcasts", 2)')
        altered = copy.deepcopy(RECORD)
        altered["browserResult"]["twoWorkers"] = {"broadcasts": 2}
        self.assertNotEqual(verdicts(altered, planted)["two workers one broadcast"], "contradicted")

    def test_planted_compare_host_to_itself(self):
        planted = mutant('"nodeStates.browser." + phase + ".sha256"]',
                         '"nodeStates.rust." + phase + ".sha256"]')
        altered = copy.deepcopy(RECORD)
        altered["nodeStates"]["browser"]["call"]["sha256"] = "a" * 64
        self.assertNotEqual(verdicts(altered, planted)["matching host call states"], "contradicted")

    def test_planted_equal_addresses(self):
        planted = mutant('lambda a, b: hash_value(a) and hash_value(b) and a != b)',
                         'lambda a, b: hash_value(a) and hash_value(b))')
        altered = copy.deepcopy(RECORD)
        for phase in ("deployment", "receipt"):
            altered["browserResult"]["localnet"][phase]["contractAddress"] = RECORD["rust"][phase]["contractAddress"]
        self.assertNotEqual(verdicts(altered, planted)["separate host contracts"], "contradicted")


if __name__ == "__main__":
    unittest.main()
