#!/usr/bin/env python3
"""Check the record of one run of the Rust, Node and Chrome hosts, without a network.

  check-host-run.py try RECORD    refuse the record, or print what ran and what was counted

run-hosts.sh writes the record. A count that a host did not report is `unconfirmed`, and a record
with such a count is refused. So is a record of another commit than the one of this checkout.
"""
import json
from pathlib import Path
import re
import runpy
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path[:0] = [str(ROOT / "scripts/proofs"), str(ROOT / "scripts")]
from record_form import COMMIT, DIGEST, Each, Least, fit, read
import development_chain
from midnight_targets import CURRENT

RECOVERY = runpy.run_path(str(ROOT / "scripts/localnet/check-host-recovery.py"))
CLIENT = "TypedWitness.ScalarWitness.claim"
UNCONFIRMED = "unconfirmed"
WORD = r"[0-9A-Za-z][0-9A-Za-z.+_-]{0,79}"
APP = {"broadcasts": 3, "submissionsAfterRefusal": 0, "privateUpdates": 1, "staleWritesRefused": 3}
RESTART = {"broadcasts": 2, "submissionsAfterRefusal": 0, "privateUpdates": 1}
RACE = {"broadcasts": 2, "privateUpdates": 1, "staleWritesRefused": 1, "writesAfterRecovery": 0}
APP_CASES = ("node-normal", "chrome-normal", "node-lost", "chrome-lost")
CASES = dict.fromkeys(APP_CASES, APP) | {
    "rust-restart": RESTART, "chrome-restart": RESTART, "chrome-two-workers": RACE}
TITLES = {
    "node-normal": "Generated app on Node", "chrome-normal": "The same app in Chrome",
    "node-lost": "Generated app on Node, the answer to the call is lost",
    "chrome-lost": "The same app in Chrome, the answer to the call is lost",
    "rust-restart": "Rust, restart before the answer",
    "chrome-restart": "Chrome, new worker while the call is pending",
    "chrome-two-workers": "Two Chrome workers finish one call"}
COLUMNS = {"broadcasts": "Broadcasts", "submissionsAfterRefusal": "Sent after a refusal",
           "privateUpdates": "Private updates", "staleWritesRefused": "Stale writes refused",
           "writesAfterRecovery": "Writes after the recovery"}
EVENTS = ("ContractDeploy", "ContractCall", "ContractCall")
STATES = ("deploymentSha256", "callSha256", "secondCallSha256")
ROW = {"event": "Contract(Deploy|Call)", "outcome": "TxApplied", "height": Least(1),
       "transactionId": DIGEST, "extrinsicHash": DIGEST, "contractAddress": DIGEST,
       "stateSha256": DIGEST}
MEANING = (
    "This is a local node with a public development wallet, not a public network.",
    "The host program drops the answer after the node took the call. The connection stays up.",
    "The private updates of the four app cases are those of the first call. Each case then makes a "
    "second call, which the broadcasts count.",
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


def check_recovery(record, cases):
    """Check the full record of the Rust and Chrome recovery, and bind it to the counted cases."""
    try:
        RECOVERY["check"](record)
    except RECOVERY["RecoveryError"] as error:
        raise SystemExit(f"host run: recovery: {error}") from error
    calls = {"rust-restart": record["rust"]["receipt"],
             "chrome-restart": record["browserResult"]["localnet"]["receipt"],
             "chrome-two-workers": {"transactionId": record["browserResult"]["twoWorkers"]["receiptId"]}}
    for name, receipt in calls.items():
        require(cases[name]["finalized"][1]["transactionId"] == receipt["transactionId"],
                f"{name}: the recovery names another call")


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
    case = {"commit": commit, "counts": Each(WORD, Least(0))}
    form = {"commit": COMMIT, "target": exactly(target()),
            "node": {**exactly(published_node()), "reported": WORD},
            "tools": Each(WORD, WORD), "build": Each(WORD, DIGEST),
            "app": {"compiled": DIGEST, "used": DIGEST, "files": Each(r"[\w.-]+\.js", DIGEST)}}
    require(record.keys() == {*form, "cases", "recovery"}, "the record has other fields")
    fit({name: record[name] for name in form}, form, "record")
    require(cases.keys() == CASES.keys(), "the record has another case")
    states = RECOVERY["reference_states"]()
    for name, found in cases.items():
        extra = {"app"} if name in APP_CASES else set()
        require(found.keys() == {*case, "sent", "finalized", *extra}, f"{name} has other fields")
        fit({key: found[key] for key in case}, case, name)
        check_chain(name, found, states)
    rows = [row for found in cases.values() for row in found["finalized"]]
    for field in ("transactionId", "extrinsicHash"):
        require(len({row[field] for row in rows}) == len(rows), f"two cases share one {field}")
    require(len({row["contractAddress"] for row in rows}) == len(cases), "two cases share a contract")
    check_app(record["app"], cases)
    check_recovery(record["recovery"], cases)


def report(record):
    """Say in a table what ran, on which versions, and what was counted."""
    node, goal, tools = record["node"], record["target"], record["tools"]
    print(f"### Hosts at {record['commit']}\n")
    print(f"- Target: ledger {goal['ledger']}, ZKIR {goal['zkir']}")
    print(f"- Node: {node['version']} with ledger {node['ledger']}, it reports {node['reported']}")
    print(f"- Chrome {tools['chrome']}, Node.js {tools['node']}, {tools['platform']} {tools['arch']}")
    print(f"- Generated client: {record['app']['compiled']}\n")
    print(f"| Case | {' | '.join(COLUMNS.values())} |")
    print(f"| --- |{' ---: |' * len(COLUMNS)}")
    for name, title in TITLES.items():
        counts = record["cases"][name]["counts"]
        print(f"| {title} | {' | '.join(str(counts.get(column, 'not asked')) for column in COLUMNS)} |")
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
