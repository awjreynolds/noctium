#!/usr/bin/env python3
"""Check the record of one run of the Rust, Node and Chrome hosts, without a network.

  check-host-run.py try RECORD    refuse the record, or print what ran and what was counted

run-hosts.sh writes the record. A count that a host did not report is `unconfirmed`, and a record
with such a count is refused. So is a record of another commit than the one of this checkout.
"""
from pathlib import Path
import re
import runpy
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path[:0] = [str(ROOT / "scripts/proofs"), str(ROOT / "scripts"), str(ROOT / "sdk/typescript/test")]
from installed.archive import FILES
from record_form import COMMIT, DIGEST, Each, Least, fit, read
import development_chain
from midnight_targets import CURRENT

RECOVERY = runpy.run_path(str(ROOT / "scripts/localnet/check-host-recovery.py"))
CLIENT = "TypedWitness.ScalarWitness.claim"
UNCONFIRMED = "unconfirmed"
WORD = r"[0-9A-Za-z][0-9A-Za-z.+_-]{0,79}"
FIRST_CALL = {"broadcasts": 3, "submissionsAfterRefusal": 0, "privateUpdates": 1, "storeRetries": 2,
              "staleWritesRefused": 3}
APP = FIRST_CALL | {"secondPrivateUpdates": 1}
RESTART = {"broadcasts": 2, "submissionsAfterRefusal": 0, "privateUpdates": 1, "storeRetries": 1}
RACE = {"broadcasts": 2, "privateUpdates": 1, "storeRetries": Least(1), "staleWritesRefused": 1,
        "writesAfterRecovery": 0}
APP_CASES = ("node-normal", "chrome-normal", "node-lost", "chrome-lost")
CASES = dict.fromkeys(APP_CASES, APP) | {
    "rust-restart": RESTART, "chrome-restart": RESTART, "chrome-two-workers": RACE}
LEDGERS = {"version": ()} | {name: (name,) for name in APP_CASES} | {
    "recovery": ("rust-restart", "chrome-restart", "chrome-two-workers")}
SEEN = {f"{host}-{mode}": {"host": host, "phaseAtRestart": phase, "restarted": True,
                           "lostStoreAnswerRecovered": mode == "lost"}
        for host in ("node", "chrome")
        for mode, phase in (("normal", "Committed"), ("lost", "Uncertain"))}
EXTRA = dict.fromkeys(APP_CASES, ("app", "seen", "receipts", "privateRevisions", "loaded")) | {
    "chrome-two-workers": ("workers", "receipts")}
WORKER = ("broadcasts", "privateCommits", "storeRetries")
GENERATED = "the generated app"
CHROME_PAGE = "our test page around the browser client"
PROGRAMS = dict.fromkeys(APP_CASES, GENERATED) | {
    "rust-restart": "our Rust host, not the generated app",
    "chrome-restart": CHROME_PAGE, "chrome-two-workers": CHROME_PAGE}
OUTSIDE, ITSELF = "the counter outside the hosts", "the host about itself"
TITLES = {
    "node-normal": "Generated app on Node, restart after the finished call",
    "chrome-normal": "The same app in Chrome, restart after the finished call",
    "node-lost": "Generated app on Node, the answer to the call is lost",
    "chrome-lost": "The same app in Chrome, the answer to the call is lost",
    "rust-restart": "The same contract in our Rust host, restart before the answer",
    "chrome-restart": "Chrome, new worker while the call is pending",
    "chrome-two-workers": "Two Chrome workers finish one call"}
COLUMNS = {"broadcasts": "Broadcasts", "submissionsAfterRefusal": "Sent after a refusal",
           "privateUpdates": "First call private updates", "secondPrivateUpdates": "Second call private updates",
           "storeRetries": "Second attempts to store",
           "staleWritesRefused": "Stale writes refused",
           "writesAfterRecovery": "Writes after the recovery"}
COUNTED_BY = dict.fromkeys(COLUMNS, ITSELF) | {
    "broadcasts": OUTSIDE, "secondPrivateUpdates": "the difference between private store revisions"}
SHARED = {"typescript/dist/" + name + ".js" for name in ("index", "binding", "transaction", "transaction-host")}
LOADED = {"node": SHARED | {"node/index.mjs", "node/transaction.mjs", "node/noctium_node.node"},
          "chrome": SHARED | {"web/transaction.mjs", "web/noctium_witness.js", "web/noctium_witness_bg.wasm"}}

EVENTS = ("ContractDeploy", "ContractCall", "ContractCall")
STATES = ("deploymentSha256", "callSha256", "secondCallSha256")
ROW = {"event": "Contract(Deploy|Call)", "outcome": "TxApplied", "height": Least(1),
       "transactionId": DIGEST, "extrinsicHash": DIGEST, "contractAddress": DIGEST,
       "stateSha256": DIGEST}
RECEIPT = {"event": "event", "height": "height", "transactionId": "transactionId",
           "extrinsicHash": "extrinsicHash", "contractAddress": "contractAddress",
           "contractStateSha256": "stateSha256"}
RECEIPTS = ("deployment", "call", "secondCall")
MEASURED = {"bundleManifestSha256": "manifest", "bundleImpactSha256": "plan",
            "providerSha256": "provider", "browserWasmSha256": "wasm"}
PACKAGE = dict.fromkeys(FILES, DIGEST)
BUILD = dict.fromkeys((*MEASURED.values(), "archive", "addon", "runtime", "auditor"), DIGEST)
MEANING = (
    "Rust runs the same compiled contract through our own Rust host. It does not run the generated "
    "app. Only Node and Chrome run that app.",
    "The counter outside the hosts counted broadcasts. The app workers read private store revisions "
    "after each call and its retries. The runner subtracts the first revision from the second.",
    "A second attempt to store is a repeat after the private value was stored. It changes nothing, "
    "and it counts neither as a private update nor as a broadcast.",
    "This is a local node with a public development wallet, not a public network.",
    "In the two normal app cases the call was finished before the restart. The new process or "
    "worker finds it committed and must not store it a second time.",
    "In the two app cases with a lost answer the host program drops the answer after the node took "
    "the call. The connection stays up. The new process or worker finds the call uncertain.",
    "Node records module and addon loads. Chrome lists resources from the restarted app worker. "
    "The runner compares SHA-256 digests of the loaded Node files and served Chrome files with the archive.",
    "The run shows that it worked once. It proves nothing about other calls.")


def require(holds, reason):
    if not holds:
        raise SystemExit(f"host run: {reason}")


def published_node():
    """Return the version and the ledger of the pinned node image."""
    release = development_chain.published("node")
    return {"image": development_chain.NODE_IMAGE,
            **{name: release[name] for name in ("version", "ledger")}}


def exactly(texts):
    return {name: re.escape(text) for name, text in texts.items()}


def target():
    return {"profile": CURRENT.name, "ledger": CURRENT.ledger, "zkir": CURRENT.zkir}


def check_counts(name, counts):
    """Refuse a count that is missing, not reported or another number than the case allows."""
    expected = CASES[name]
    require(isinstance(counts, dict), f"{name} has no counts")
    for count, number in expected.items():
        require(count in counts, f"{name}: the count {count} is missing")
        require(counts[count] != UNCONFIRMED, f"{name}: {count} is unconfirmed")
        fit(counts[count], number, f"{name}.{count}")
    require(counts.keys() == expected.keys(), f"{name} has another count")


def check_chain(name, case, states):
    """Require that each broadcast is one finalized transaction, in the order of the case."""
    rows, sent = case["finalized"], case["sent"]
    number = CASES[name]["broadcasts"]
    require(len(sent) == number, f"{name}: {len(sent)} noted broadcasts, not {number}")
    require(len(rows) == number, f"{name}: {len(rows)} finalized transactions, not {number}")
    for place, row in enumerate(rows):
        fit(row, ROW, f"{name}.finalized.{place}")
    require([row["extrinsicHash"] for row in rows] == sent,
            f"{name}: the node finalized other transactions than the host sent")
    require(tuple(row["event"] for row in rows) == EVENTS[:number], f"{name}: other events")
    require(len({row["contractAddress"] for row in rows}) == 1, f"{name}: more than one contract")
    heights = [row["height"] for row in rows]
    require(heights == sorted(set(heights)), f"{name}: another order of the blocks")
    require([row["stateSha256"] for row in rows] == [states[key] for key in STATES[:number]],
            f"{name}: another final state than the other hosts")


def check_app(app, cases):
    """Require one unchanged compiler output, and the same files for each of the four app cases."""
    require(app["compiled"] == app["used"], "the app uses another client than the compiler wrote")
    require({"app.js", "recover.js", f"{CLIENT}.js"} <= app["files"].keys(), "an app file is missing")
    for name in APP_CASES:
        require(cases[name]["app"] == app["files"], f"{name} ran other app files")


def check_store(name, revisions):
    """Require one private store revision per call, including recovery and retries."""
    first = 2 if name.startswith("node-") else 1
    fit(revisions, {"first": first, "second": first + 1}, f"{name}.privateRevisions")


def check_loaded(name, loaded, package):
    """Require exactly the runtime files of this host with the digests of the installed archive."""
    host = name.split("-")[0]
    fit(loaded, {path: package[path] for path in LOADED[host]}, f"{name}.loaded")


def check_package(build, cases):
    """Bind both sets of loads to the archive inventory and the measured binaries."""
    package = build["packageFiles"]
    require(package["node/noctium_node.node"] == build["addon"], "the archive has another addon")
    require(package["web/noctium_witness_bg.wasm"] == build["wasm"], "the archive has another wasm")
    for name in APP_CASES:
        check_loaded(name, cases[name]["loaded"], package)


def check_seen(name, seen):
    """Refuse a worker that says it ran on another host, or saw another answer, than its case."""
    require(isinstance(seen, dict) and seen.keys() == SEEN[name].keys(),
            f"{name}: the worker did not report what it saw")
    for field, value in SEEN[name].items():
        require(type(seen[field]) is type(value) and seen[field] == value,
                f"{name}: the worker reported another {field}")


def check_receipts(name, receipts, rows):
    """Require that the host names each finalized transaction of its case in every shared field."""
    roles = RECEIPTS[:len(rows)]
    require(isinstance(receipts, dict) and receipts.keys() == set(roles),
            f"{name}: the host gave other receipts")
    for role, row in zip(roles, rows, strict=True):
        receipt = receipts[role]
        require(isinstance(receipt, dict) and receipt.keys() == RECEIPT.keys(),
                f"{name}: the receipt of the {role} has other fields")
        named = {RECEIPT[field]: str(value) for field, value in receipt.items()}
        named["event"] = f"Contract{receipt['event']}"
        for field, value in named.items():
            require(value == str(row[field]), f"{name}: the {role} has another {field} on the node")


def check_workers(case):
    """Require the numbers of both workers, and that the counts of the case are their sums."""
    name = "chrome-two-workers"
    fit(case["workers"], {worker: dict.fromkeys(WORKER, Least(0)) for worker in ("a", "b")},
        f"{name}.workers")
    total = {field: sum(row[field] for row in case["workers"].values()) for field in WORKER}
    counts = case["counts"]
    require(counts["storeRetries"] == total["storeRetries"]
            and counts["writesAfterRecovery"] == total["broadcasts"] + total["privateCommits"],
            f"{name}: the counts are not the sum of both workers")


def check_logs(logs, cases):
    """Require that everything the counters noted belongs to a case, and that nothing failed."""
    require(isinstance(logs, dict) and logs.keys() == LEDGERS.keys(),
            "the record has not the log of every counter")
    for ledger, names in LEDGERS.items():
        log = logs[ledger]
        require(isinstance(log, dict) and log.keys() == {"sent", "failures"},
                f"the log of {ledger} has other fields")
        require(log["failures"] == [], f"the counter of {ledger} failed: {log['failures']}")
        require(log["sent"] == [sent for name in names for sent in cases[name]["sent"]],
                f"the counter of {ledger} noted a broadcast that belongs to no case")


def check_measured(record, recovery):
    """Require that the recovery ran on the commit, the build and the Chrome of this run."""
    require(recovery["revision"] == record["commit"], "the recovery is of another commit")
    for field, name in MEASURED.items():
        require(recovery[field] == record["build"][name], f"the recovery used another {name}")
    require(recovery["browser"].split()[-1] == record["tools"].get("chrome"),
            "the recovery used another Chrome")


def check_node_rows(name, observed, rows):
    """Compare the rows that the recovery read from the node with those of the counted case."""
    for role, row in zip(RECEIPTS, rows, strict=False):
        for field in ROW:
            require(observed[role][field] == row[field],
                    f"{name}: the recovery has another {field} of the {role}")


def check_recovery(record, cases):
    """Check the full record of the Rust and Chrome recovery, and bind it to the counted cases."""
    try:
        RECOVERY["check"](record)
    except RECOVERY["RecoveryError"] as error:
        raise SystemExit(f"host run: recovery: {error}") from error
    for name, host in (("rust-restart", "rust"), ("chrome-restart", "browser")):
        check_node_rows(name, record["nodeTransactions"][host], cases[name]["finalized"])
    race = "chrome-two-workers"
    require(cases[race]["finalized"][1]["transactionId"]
            == record["browserResult"]["twoWorkers"]["receiptId"],
            f"{race}: the recovery names another call")


def check(record, commit):
    """Refuse a record that does not show every case of one commit."""
    require(isinstance(record, dict), "the record is no object")
    require(record.get("commit") == commit, "the record is of another commit")
    cases = record.get("cases")
    require(isinstance(cases, dict), "the record has no cases")
    problems = [f"the run failed: {record['failed']}"] if "failed" in record else []
    for name in CASES:
        if not isinstance(cases.get(name), dict):
            problems.append(f"{name} did not run")
        elif "failed" in cases[name]:
            problems.append(f"{name} failed: {cases[name]['failed']}")
    require(not problems, "; ".join(problems))
    for name in CASES:
        check_counts(name, cases[name].get("counts"))
    form = {"commit": COMMIT, "programs": exactly(PROGRAMS), "countedBy": exactly(COUNTED_BY),
            "target": exactly(target()),
            "node": {**exactly(published_node()), "reported": WORD},
            "tools": Each(WORD, WORD), "build": {**BUILD, "packageFiles": PACKAGE},
            "app": {"compiled": DIGEST, "used": DIGEST, "files": Each(r"[\w.-]+\.js", DIGEST)}}
    require(record.keys() == {*form, "logs", "cases", "recovery"}, "the record has other fields")
    fit({name: record[name] for name in form}, form, "record")
    require(cases.keys() == CASES.keys(), "the record has another case")
    check_cases(cases, commit)
    check_logs(record["logs"], cases)
    check_app(record["app"], cases)
    check_recovery(record["recovery"], cases)
    check_measured(record, record["recovery"])
    check_package(record["build"], cases)


def check_cases(cases, commit):
    """Check what each case kept, and that no two cases share a transaction or a contract."""
    case = {"commit": commit, "counts": Each(WORD, Least(0))}
    states = RECOVERY["reference_states"]()
    for name, found in cases.items():
        require(found.keys() == {*case, "sent", "finalized", *EXTRA.get(name, ())},
                f"{name} has other fields")
        fit({key: found[key] for key in case}, case, name)
        check_chain(name, found, states)
        if name in SEEN:
            check_seen(name, found["seen"])
            check_store(name, found["privateRevisions"])
        if name in EXTRA:
            check_receipts(name, found["receipts"], found["finalized"])
    check_workers(cases["chrome-two-workers"])
    rows = [row for found in cases.values() for row in found["finalized"]]
    for field in ("transactionId", "extrinsicHash"):
        require(len({row[field] for row in rows}) == len(rows), f"two cases share one {field}")
    require(len({row["contractAddress"] for row in rows}) == len(cases), "two cases share a contract")


def report(record):
    """Say in a table what ran, on which versions, and what was counted."""
    node, goal, tools = record["node"], record["target"], record["tools"]
    print(f"### Hosts at {record['commit']}\n")
    print(f"- Target: ledger {goal['ledger']}, ZKIR {goal['zkir']}")
    print(f"- Node: {node['version']} with ledger {node['ledger']}, it reports {node['reported']}")
    print(f"- Chrome {tools['chrome']}, Node.js {tools['node']}, {tools['platform']} {tools['arch']}")
    print(f"- Generated client: {record['app']['compiled']}\n")
    print(f"| Case | Program | {' | '.join(COLUMNS.values())} |")
    print(f"| --- | --- |{' ---: |' * len(COLUMNS)}")
    print(f"| Who counted | | {' | '.join(record['countedBy'][column] for column in COLUMNS)} |")
    for name, title in TITLES.items():
        counts = record["cases"][name]["counts"]
        numbers = " | ".join(str(counts.get(column, "not asked")) for column in COLUMNS)
        print(f"| {title} | {record['programs'][name]} | {numbers} |")
    print("\nEach broadcast is one finalized transaction, and all hosts reach the same states.")
    if node["ledger"] != goal["ledger"]:
        print(f"The node runs ledger {node['ledger']}, not the target {goal['ledger']}. No node with "
              "the target ledger took part.")
    print("\n".join(MEANING))


def main():
    if len(sys.argv) != 3 or sys.argv[1] != "try":
        raise SystemExit(__doc__)
    commit = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=ROOT, text=True).strip()
    record = read(Path(sys.argv[2]))
    check(record, commit)
    report(record)


if __name__ == "__main__":
    main()
