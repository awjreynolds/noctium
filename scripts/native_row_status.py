from graphlib import TopologicalSorter
import re

from midnight_targets import CURRENT
import native_220_receipts as receipts
from paused_hosts import paused

PROFILE = CURRENT.profile_path


def row_state(outcome):
    """Classify one replayed row and list what a stale row still needs."""
    failed = [f"fix the failing check: {f['check']}" for f in outcome["failures"]]
    live = any(r["live"] for r in outcome["receipts"].values())
    runs = [f"repeat the {'live' if r['live'] else 'local'} run in {name}: {r['state']}"
              for name, r in outcome["receipts"].items() if not receipts.holds(r)]
    state = receipts.IDENTICAL if live else receipts.REPLAYED
    if failed or runs:
        state = receipts.FAILED if failed else receipts.STALE
    needs = failed + runs
    entry = {"state": state, "steps": len(outcome["steps"]), "receipts": outcome["receipts"]}
    return {**entry, "needs": needs} if needs else entry


def block_dependents(inventory, states):
    """A row stays open while any behaviour it depends on is open."""
    graph = {k: e["row"]["dependencies"] for k, e in inventory.rows.items()}
    for key in TopologicalSorter(graph).static_order():
        blocked = [d for d in graph[key] if not is_accepted(states[d])]
        if blocked:
            states[key]["blockedBy"] = sorted(blocked)


def has_passed(state):
    return state["state"] in (receipts.REPLAYED, receipts.IDENTICAL)


def is_accepted(state):
    return has_passed(state) and not {"blockedBy", "awaitsReader"} & state.keys()


def reviewed_files(row):
    """List the files that a review names for a row, with the current target profile.

    These are its evidence, its path and what its earlier result lists. The replay itself lists
    the test files.
    """
    named = dict.fromkeys([*row["evidence"], *re.split(r" -> | \+ |, ", row["path"])])
    kept = [f for f in row["result"]["files"]
            if not paused(f) and (f in named or not f.startswith(("runtime/tests/", "profiles/")))]
    return list(dict.fromkeys([*kept, *named, PROFILE]))


def row_blockers(inventory, states, outcomes, pending, missing):
    graph = {key: entry["row"]["dependencies"] for key, entry in inventory.rows.items()}
    blockers = {}
    for key in TopologicalSorter(graph).static_order():
        entry = inventory.rows[key]
        row = entry["row"]
        state = states[key]
        if state["state"] == "paused":
            blockers[key] = ["paused"]
            continue
        paths = {"docs/compatibility/native-220.json", "docs/compatibility/native-220-replay.json",
                 entry["record"], *reviewed_files(row), *outcomes[key]["reads"],
                 *inventory.records[entry["record"]]["sharedInputs"]}
        reasons = set(missing) | {"pending: " + name for name in paths & pending.keys()}
        reasons.update(state.get("needs", []))
        if state.get("awaitsReader"):
            reasons.add("awaits reader")
        if not has_passed(state):
            reasons.add(state["state"])
        for dependency in graph[key]:
            reasons.update(blockers[dependency])
        if reasons:
            state["blockedBy"] = sorted(set(state.get("blockedBy", [])) | reasons)
        blockers[key] = sorted(reasons)
    return {"rows": blockers, "onlyR10": sum(items == ["R10"] for items in blockers.values())}
