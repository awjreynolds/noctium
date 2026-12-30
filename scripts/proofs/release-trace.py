#!/usr/bin/env python3
"""Check the record of a run of the two-code release on a local node, without a network.

  release-trace.py              check docs/development/release-trace.json
  release-trace.py try LIVE     check the record of replay-either-key-localnet.sh --release
  release-trace.py write LIVE   check it and write it to docs/development/release-trace.json

The live program of the emergency stop makes both runs. This check is separate, because
stop-trace.py also compares its record with the signed claim and the hostile values of the stop.
"""
import json
from pathlib import Path
import re
import runpy
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from record_form import COMMIT, DIGEST, Least, fit, read
import rebuild_stop_state

ROOT = Path(__file__).resolve().parents[2]
STOP = runpy.run_path(str(ROOT / "scripts/proofs/stop-trace.py"))
digest, differences, at_commit = (STOP[name] for name in ("digest", "differences", "at_commit"))
NODE, PROFILE = STOP["NODE"], STOP["PROFILE"]
TRACE = "docs/development/release-trace.json"
CONTRACT = "examples/TwoPersonBlind/Contract.lean"
PLAN_FILE = "tests/fixtures/whole-call/TwoCodeRelease.approve.impact.json"
VERIFIER_FILE = "tests/fixtures/release-state/verifier-key.bin"
CIRCUIT_FILE = "tests/fixtures/whole-call/TwoCodeRelease.approve.zkir"
LITERALS = runpy.run_path(str(ROOT / "scripts/proofs/write-circuit-bytes.py"))["literals"]
LOCAL, BY_NODE = "before the proof", "by the node, StaleState/ReadMismatch/104"
ORDERS = {"AB": ("A", "B", ("A", "B")), "BA": ("B", "A", ("A", "A"))}
ACCEPTED = ("2", "5")
FOLLOWED = 20
MEANING = (
    "This is a local node, not a public network.",
    "The run shows that it worked once. It proves nothing about other calls.",
    "Code B before code A releases too: the rules name no order.",
    "The node refused each late call because the state had changed after its proof. In run BA this "
    "also hit a right code: its first proof was lost, and a new one was accepted.",
    "Our client made no proof with a wrong code or with a code that was already used, so the node "
    "never saw such a call. It saw only the late calls, which were proved before.")
OTHER_LEDGER = "The node runs ledger {found}, not the target {target}. The library of the target " \
    "checked the same calls in the client. No node with the target ledger took part."
UNCHECKED = ("that the run happened", "manifestSha256",
             "the two fingerprints, which come from the run",
             "addresses, blocks and transactions, except that no value stands for two things",
             "heights, except their order")


def require(holds, reason):
    if not holds:
        raise SystemExit(f"release trace: {reason}")


def refusals():
    """Return the refusal of each expected value that the client changed on the installed state."""
    text = "TwoCodeRelease: {} differs from the offline expectation"
    cells = ("approvedA", "approvedB", "fingerprintA", "fingerprintB")
    return {"verifierKey": text.format("the installed verifier key")} | dict.fromkeys(
        cells, text.format("the first state"))


def run_form(order):
    """Return the form of one run: a deployment and eight calls, of which two are accepted."""
    readback = STOP["READBACK"]
    one, two, rivals = ORDERS[order]
    calls = {str(place): {"code": code, "refused": LOCAL} for place, code in enumerate(
        ("wrong", one, one, "wrong", two, one, two, "wrong"), start=1)}
    for place, code, rival in zip(ACCEPTED, (one, two), rivals, strict=True):
        calls[place] = {"code": code} | readback | {"rival": {
            "code": rival, "refused": re.escape(BY_NODE), "stateSha256": DIGEST,
            "absentFrom": Least(1), "absentTo": Least(1)}}
    return {"address": DIGEST, "deploy": readback | {"refused": refusals()}, "calls": calls}


LIVE = {"commit": COMMIT, "node": f"{NODE}@sha256:{DIGEST}", "profile": re.escape(PROFILE),
        "contractSha256": DIGEST, "circuitSha256": DIGEST, "circuitBytes": Least(1),
        "planSha256": DIGEST, "manifestSha256": DIGEST,
        "expected": {"verifierSha256": DIGEST, "stateSha256": DIGEST},
        "fingerprints": {"A": DIGEST, "B": DIGEST},
        "runs": {order: run_form(order) for order in ORDERS}}


def state(key, fingerprints, approved):
    """Rebuild one state from Midnight's source, without a record or our runtime."""
    cell = rebuild_stop_state.cell
    values = [cell(bytes.fromhex(fingerprints[name]), 32) for name in "AB"]
    values += [cell(bytes([name in approved]), 1) for name in "AB"]
    return digest(rebuild_stop_state.contract(values, key, operation=b"approve"))


def check_run(order, run, key, live):
    """Refuse a run whose keys, states or heights are not those of the rules."""
    one = ORDERS[order][0]
    first, second = (run["calls"][place] for place in ACCEPTED)
    approved = ("", one, "AB")
    for entry, codes in zip((run["deploy"], first, second), approved, strict=True):
        place = f"run {order} with {codes or 'no'} code approved"
        require(entry["verifierSha256"] == digest(key), f"{place}: another installed key")
        require(entry["stateSha256"] == state(key, live["fingerprints"], codes),
                f"{place}: another state than the rules give")
        require(entry["height"] <= entry["readAtHeight"], f"{place}: a read before its block")
        if rival := entry.get("rival"):
            require(rival["stateSha256"] == entry["stateSha256"],
                    f"{place}: the late call changed the state")
            require(entry["readAtHeight"] <= rival["absentFrom"],
                    f"{place}: the late call was sent before the state was read")
            require(2 <= rival["absentTo"] - rival["absentFrom"] <= FOLLOWED,
                    f"{place}: the late call was not followed for 2 to {FOLLOWED} blocks")
    require(run["deploy"]["readAtHeight"] < first["height"],
            f"run {order}: the readback is not before the first call")
    require(first["rival"]["absentTo"] < second["height"],
            f"run {order}: the calls overlap")


def one_meaning(live):
    """Refuse one value for two things, and two blocks at one height."""
    entries = [entry for run in live["runs"].values()
               for entry in (run["deploy"], *(run["calls"][place] for place in ACCEPTED))]
    blocks = {(entry[height], entry[block]) for entry in entries
              for height, block in (("height", "block"), ("readAtHeight", "readAtBlock"))}
    heights, hashes = zip(*blocks, strict=True)
    require(len(blocks) == len(set(heights)) == len(set(hashes)),
            "a height names two blocks, or a block has two heights")
    single = [run["address"] for run in live["runs"].values()] + [*hashes]
    single += [entry["transaction"] for entry in entries] + [*live["fingerprints"].values()]
    single += [live[f"{name}Sha256"] for name in ("contract", "circuit", "plan", "manifest")]
    single += [live["expected"]["verifierSha256"], *{entry["stateSha256"] for entry in entries}]
    twice = sorted({value for value in single if single.count(value) > 1})
    require(not twice, f"{twice and twice[0]} stands for two things")


def proved(root):
    """Return the kept circuit when the Lean files of the theorem are exactly the ones that hold it."""
    data = (root / CIRCUIT_FILE).read_bytes()
    for path, text in LITERALS(ROOT / "proofs", "CircuitBytes", data).items():
        name = path.relative_to(ROOT)
        require((root / name).read_text() == text, f"{name} holds another circuit than {CIRCUIT_FILE}")
    return data


def repository(root):
    """Read what this checkout says about the release."""
    circuit = proved(root)
    files = {name: digest((root / name).read_bytes()) for name in (CONTRACT, PLAN_FILE)}
    nodes = {f"{NODE}@{row['images'][NODE]}": {key: row[key] for key in ("version", "ledger")}
             for row in read(root / "midnight-releases.json")["releases"]
             if NODE in row.get("images", {})}
    target = read(root / f"profiles/{PROFILE}-target.json")
    return {"key": (root / VERIFIER_FILE).read_bytes(), "nodes": nodes, "fixed": {
        "operation": "TwoCodeRelease.approve", "files": files,
        "circuit": {"file": "TwoCodeRelease.approve.zkir", "bytes": len(circuit),
                    "sha256": digest(circuit)},
        "target": {key: target[key] for key in ("ledger", "zkir")}}}


def build(facts, live):
    """Return the trace of one live run in this repository, or refuse the run."""
    fit(live, LIVE, "live")
    fixed, key = facts["fixed"], facts["key"]
    require((live["circuitBytes"], live["circuitSha256"])
            == (fixed["circuit"]["bytes"], fixed["circuit"]["sha256"]),
            "the run installed another circuit")
    require(live["contractSha256"] == fixed["files"][CONTRACT], "the run used another contract")
    require(live["planSha256"] == fixed["files"][PLAN_FILE], "the run used another plan")
    require(live["node"] in facts["nodes"], "the node is no published version")
    require(live["expected"] == {"verifierSha256": digest(key),
                                 "stateSha256": state(key, live["fingerprints"], "")},
            "the expected key or first state is another one")
    for order, run in live["runs"].items():
        check_run(order, run, key, live)
    ends = live["runs"]["AB"]["calls"]["5"]["rival"]["absentTo"]
    require(ends < live["runs"]["BA"]["deploy"]["height"], "the two runs overlap")
    one_meaning(live)
    node, target = facts["nodes"][live["node"]], fixed["target"]["ledger"]
    other = [] if node["ledger"] == target else [
        OTHER_LEDGER.format(found=node["ledger"], target=target)]
    return fixed | {"commit": live["commit"], "node": node, "meaning": [*MEANING, *other],
                    "live": live}


def compare(facts, trace):
    """Refuse a trace that these facts and its own live run do not give."""
    require(isinstance(trace, dict), "the record is no object")
    changed = list(differences(trace, build(facts, trace.get("live"))))
    require(not changed, f"another value than this repository gives: {', '.join(changed)}")


def check(root, trace):
    """Refuse a trace that this repository does not give. Return what was not checked."""
    compare(repository(root), trace)
    known = at_commit(root, trace["commit"], trace["files"])
    absent = [] if known else [f"commit {trace['commit']}, which this clone does not have"]
    return [*UNCHECKED, *absent]


def main():
    if len(sys.argv) == 3 and sys.argv[1] in ("try", "write"):
        trace = build(repository(ROOT), read(Path(sys.argv[2])))
        unchecked = check(ROOT, trace)
        require(unchecked == [*UNCHECKED], "the named commit is missing")
        if sys.argv[1] == "write":
            (ROOT / TRACE).write_text(json.dumps(trace, indent=2, ensure_ascii=False) + "\n")
    elif len(sys.argv) == 1:
        trace = read(ROOT / TRACE)
        unchecked = check(ROOT, trace)
    else:
        raise SystemExit(__doc__)
    heights = [str(run["calls"]["5"]["height"]) for run in trace["live"]["runs"].values()]
    print(f"PASS two fresh contracts with the circuit {trace['circuit']['sha256']} "
          f"released after both codes, in blocks {' and '.join(heights)}")
    print("Not checked: " + "; ".join(unchecked))


if __name__ == "__main__":
    main()
