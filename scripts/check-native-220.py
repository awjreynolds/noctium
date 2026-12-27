#!/usr/bin/env python3
"""Check the milestone inventory and reviewed result bindings without running row commands."""
import argparse
import record_pins
from collections import Counter
import functools
from graphlib import TopologicalSorter
import hashlib
import json
from pathlib import Path
import re

from midnight_targets import CURRENT
import native_220_receipts as receipts
from paused_hosts import paused
from code_rules.native_rows import RECORDS
from code_rules.withdrawn_rows import corrected_text, load as load_withdrawals, published_row, result_digest

ROOT = Path(__file__).resolve().parents[1]
TABLE = ROOT / "docs/compatibility/native-220.json"
REPLAY = ROOT / "docs/compatibility/native-220-replay.json"
RECIPES = ROOT / "docs/compatibility/native-220-recipes.json"
MATRIX = ROOT / "docs/compatibility/compact-feature-matrix.json"
PIN_ROOT = ROOT
SOURCE = "00aaaa196402f7e2ac4be2c964837005f6f2d758"
WITHDRAWAL_REPLAY = "4cac5a9a2ce1a6e9a1902846b63cc2e3f0c5e5ee"
WITHDRAWAL_BASE = "e0b05ec3f14a6146d2fbb1123acf2f2bcc82ec7b"
SCOPE_SHA = "c59e8f26b4d5cb114bcff595503863e9a3d0b55019448139ca402e3e81758562"
PROFILE = CURRENT.profile_path
PROFILE_SHA = "3fbf0838a7af4a60eed2ec47f8148c789ab5d3ab76f281a688ac38abe54be871"
STATUSES = {"paused", "accepted", "needs evidence", "needs implementation", "blocked"}
SUMMARY_DOC = ROOT / "docs/compatibility/native-220.md"
FIELDS = ("id", "behavior", "domain", "success", "boundary", "path", "check", "owner", "requiredWork")


def summary_line(counts):
    open_rows = sum(counts[status] for status in ("needs evidence", "needs implementation", "blocked"))
    accepted, paused_rows = counts["accepted"], counts["paused"]
    return (f"The table currently lists {accepted} accepted row{'s' if accepted != 1 else ''}, "
            f"{open_rows} open row{'s' if open_rows != 1 else ''} and "
            f"{paused_rows} paused row{'s' if paused_rows != 1 else ''}.")


def write_summary(counts, path=None):
    path = path or SUMMARY_DOC
    document = path.read_text()
    updated, changed = re.subn(r"The table currently lists [^.]+\.", summary_line(counts), document)
    if changed != 2:
        try:
            name = path.relative_to(ROOT)
        except ValueError:
            name = path
        raise ValueError(f"expected two generated count lines in {name}, found {changed}")
    path.write_text(updated)


def check_summary(counts, path=None):
    path = path or SUMMARY_DOC
    expected = summary_line(counts)
    document = path.read_text()
    lines = re.findall(r"The table currently lists [^.]+\.", document)
    if lines != [expected, expected]:
        raise ValueError("native guide counts do not match native-220.json; run check-native-220.py --write-summary")


@functools.cache
def row_commands():
    """Return the command of each row, which the recipes hold."""
    return json.loads(RECIPES.read_bytes())["commands"]


@functools.cache
def pinned_inputs():
    """Return the pinned digest of each input that the recipes take from outside the repository."""
    return {f"build/{item['path']}": item["sha256"]
            for item in json.loads(RECIPES.read_bytes())["external"].values()}


def digest(data):
    return hashlib.sha256(data).hexdigest()


def record_register():
    """Record the digest of the reviewed Compact register in the R11 pins."""
    table = json.loads(TABLE.read_bytes())
    check_register({row["id"] for row in table["rows"]}, json.loads(MATRIX.read_bytes())["features"])
    record_pins.save("compact-register", {"registerSha256": digest(MATRIX.read_bytes())}, PIN_ROOT)


def file_hash(name):
    path = (ROOT / name).resolve()
    if not path.is_relative_to(ROOT) or not path.is_file():
        raise ValueError(f"missing or external evidence path {name}")
    return digest(path.read_bytes())


def check_scope(ids):
    counts = Counter(ids)
    duplicate = [key for key, n in counts.items() if n != 1]
    if duplicate:
        raise ValueError(f"duplicate IDs {duplicate}")
    if len(counts) != 220:
        raise ValueError(f"expected 220 IDs, found {len(counts)}")
    if digest("".join(i + "\n" for i in sorted(ids)).encode("ascii")) != SCOPE_SHA:
        raise ValueError("scope digest mismatch")


def check_register(ids, features):
    """Require a register row for each milestone ID. Later Compact releases add other rows."""
    absent = ids - {feature["id"] for feature in features}
    if absent:
        raise ValueError(f"no register row for {sorted(absent)}")


def check_source(receipt):
    sources, hashes = receipt["source"], receipt["sourceSha256"]
    if isinstance(sources, str):
        hashes = {sources: hashes}
    elif (not isinstance(sources, list) or not sources or not isinstance(hashes, dict)
          or not set(sources) <= hashes.keys()):
        raise ValueError("incomplete receipt source hashes")
    # Multi-source records also bind harnesses, public headers and the lockfile.
    for name, expected in hashes.items():
        if file_hash(name) != expected:
            raise ValueError(f"stale source for {name}")


def check_receipts(files):
    for name in files:
        if name.endswith(".json"):
            data = json.loads((ROOT / name).read_bytes())
            if isinstance(data, dict) and "sourceSha256" in data and "source" in data:
                check_source(data)


def subject(row):
    row = {**row, "check": row_commands()[row["id"]]}
    fields = {key: row[key] for key in (*FIELDS, "dependencies", "evidence")}
    return digest(json.dumps(fields, sort_keys=True, separators=(",", ":")).encode())


def production_paths(row):
    return re.split(r" -> | \+ |, ", row["path"])


def check_inputs(key, inputs):
    if not isinstance(inputs, dict) or not inputs:
        raise ValueError(f"{key} missing input hashes")
    for name, expected in inputs.items():
        if file_hash(name) != expected:
            raise ValueError(f"{key} stale evidence {name}")
    check_receipts(inputs)


def check_test_files(key, files):
    """Compare the files that the tests of a row read with this checkout.

    A pinned input that this checkout does not hold is compared with its pin.
    """
    if not isinstance(files, dict):
        raise ValueError(f"{key} does not list the files that its tests read")
    for name, expected in files.items():
        found = receipts.digest_content(ROOT / name)
        if (pinned_inputs().get(name) if found is None else found) != expected:
            raise ValueError(f"{key} stale test file {name}")


def check_result(row):
    key = row["id"]
    result = row.get("result")
    if not result or result.get("subjectSha256") != subject(row):
        raise ValueError(f"{key} missing or mismatched result")
    inputs = result["files"]
    if any(map(paused, [*inputs, *result.get("testFiles", {})])):
        raise ValueError(f"{key} counts paused host evidence")
    required = set(row["evidence"]) | set(production_paths(row))
    if not required <= inputs.keys() or inputs.get(PROFILE) != PROFILE_SHA:
        raise ValueError(f"{key} incomplete inputs or wrong profile")
    check_inputs(key, inputs)
    check_test_files(key, result.get("testFiles"))
    if not all(result.get(field, "").strip() for field in
               ("revision", "positive", "negative", "review", "record", "resolution")):
        raise ValueError(f"{key} incomplete review")
    if result["record"] not in inputs:
        raise ValueError(f"{key} unbound observation record")
    record = json.loads((ROOT / result["record"]).read_bytes())
    check_inputs(key, record["sharedInputs"])
    observation = record["observations"][key]
    checks = observation["checks"]
    if any(map(paused, checks)):
        raise ValueError(f"{key} counts a paused host check")
    if (not isinstance(checks, list) or not checks
            or not all(isinstance(name, str) and name.strip() for name in checks)
            or len(set(checks)) != len(checks)):
        raise ValueError(f"{key} missing or duplicate check names")
    if (record["revision"] != result["revision"] or
            not re.fullmatch(r"[0-9a-f]{40}", record["revision"]) or
            record["profileSha256"] != PROFILE_SHA or
            observation["subjectSha256"] != subject(row) or
            observation["positive"] != result["positive"] or
            observation["negative"] != result["negative"] or
            observation["passed"] is not True):
        raise ValueError(f"{key} mismatched observation")


def check_replayed(row, state, revision):
    """Tie a row's status to its recorded replay and to the receipts it cites."""
    key = row["id"]
    if (row["status"] == "paused") != (state["state"] == "paused"):
        raise ValueError(f"{key} inconsistent paused status")
    holds = (state["state"] in (receipts.REPLAYED, receipts.IDENTICAL)
             and not {"blockedBy", "awaitsReader"} & state.keys())
    if holds != (row["status"] == "accepted"):
        raise ValueError(f"{key} status disagrees with its replay state {state['state']}")
    if row["status"] in ("needs evidence", "needs implementation", "blocked") and not (
            state.get("needs") or state.get("blockedBy") or state.get("awaitsReader")
            or state["state"] == "needs replay" and row.get("requiredWork", "").strip()):
        raise ValueError(f"{key} open row has no current reason")
    if not holds:
        return
    if row["result"]["revision"] != revision:
        raise ValueError(f"{key} result and replay name different revisions")
    cited = {name for name in row["evidence"] if receipts.is_receipt(name)}
    if cited != state["receipts"].keys():
        raise ValueError(f"{key} receipts missing from its replay")
    live = False
    for name, match in state["receipts"].items():
        check = json.loads(RECIPES.read_bytes())["receiptChecks"].get(name)
        found = receipts.compare(name, receipts.load(ROOT, name), match["matched"], check)
        found = receipts.check_execution(ROOT, name, found, match.get("execution"))
        if found != match:
            raise ValueError(f"{key} replay misreports {name}")
        if not receipts.holds(found):
            raise ValueError(f"{key} receipt {name} has {found['state']}")
        live |= found["live"]
    if live != (state["state"] == receipts.IDENTICAL):
        raise ValueError(f"{key} replay state does not say whether it relies on a live receipt")


def check_replay(rows, replay):
    if replay["version"] != 1 or replay["rows"].keys() != {row["id"] for row in rows}:
        raise ValueError("replay record does not cover the 220 rows")
    for row in rows:
        check_replayed(row, replay["rows"][row["id"]], replay["revision"])


def check_withdrawals(rows, replay):
    manifest = load_withdrawals(ROOT)
    if manifest["baseRevision"] != WITHDRAWAL_BASE:
        raise ValueError(f"withdrawal manifest has wrong base {manifest['baseRevision']}")
    current = {row["id"]: row for row in rows}
    for key, item in manifest.get("resolved", {}).items():
        row = current[key]
        result = row["result"]
        if (row["status"] != "accepted" or result_digest(result) == item["baseResultSha256"]
                or result["revision"] != replay["revision"]
                or result.get("acceptance", {}).get("commit") != replay["revision"]):
            raise ValueError(f"{key} resolved withdrawal needs a fresh reviewed result")
    for key, item in manifest["domainWithdrawals"].items():
        row = current[key]
        if row["status"] != "needs evidence" or result_digest(published_row(row)) != (
                item.get("correctedRowSha256", item["publishedRowSha256"])):
            raise ValueError(f"{key} domain withdrawal requires the open published row")
    records = {}
    recipes = json.loads(RECIPES.read_bytes())
    for key, item in manifest.get("corrections", {}).items():
        row = current.get(key, {})
        record = (row.get("result") or {}).get("record")
        if not record or record not in RECORDS:
            raise ValueError(f"{key} missing result of corrected row")
        if record not in records:
            records[record] = json.loads((ROOT / record).read_bytes())["observations"]
        if not corrected_text(item, row, records[record].get(key, {}), recipes):
            raise ValueError(f"{key} correction needs the exact open row and an unpassed observation")
    for key, entry in manifest["rows"].items():
        row = current.get(key)
        if row is None:
            raise ValueError(f"{key} withdrawal names a missing row")
        if row.get("status") != entry["withdrawnStatus"]:
            raise ValueError(f"{key} withdrawal must be removed after status changes")
        result = row.get("result")
        if (not isinstance(result, dict)
                or result.get("subjectSha256") != entry["baseSubjectSha256"]
                or result_digest(result) != entry["baseResultSha256"]):
            raise ValueError(f"{key} withdrawal requires its old result to stay unchanged")
        state = replay["rows"].get(key)
        base_revision = entry.get("baseRevision", manifest["baseRevision"])
        expected_state = ("paused" if entry["withdrawnStatus"] == "paused" else
                          receipts.STALE if base_revision == WITHDRAWAL_BASE and replay.get("revision") == WITHDRAWAL_REPLAY else None)
        if not isinstance(state, dict) or (expected_state and state.get("state") != expected_state):
            raise ValueError(f"{key} withdrawal does not have its expected replay state")


def validate(table, final=False):
    if table["source"] != SOURCE or table["version"] != 1:
        raise ValueError("wrong frozen revision or schema")
    pins = record_pins.load("compact-register", {"registerSha256"}, PIN_ROOT)
    if digest(MATRIX.read_bytes()) != pins["registerSha256"] or file_hash(PROFILE) != PROFILE_SHA:
        raise ValueError("matrix or native target changed")
    rows = table["rows"]
    check_scope([r["id"] for r in rows])
    check_register({r["id"] for r in rows}, json.loads(MATRIX.read_bytes())["features"])
    index = {r["id"]: r for r in rows}
    if row_commands().keys() != index.keys():
        raise ValueError("recipes do not cover the 220 rows")
    graph = TopologicalSorter()
    for key, row in index.items():
        status = row["status"]
        criterion = {**row, "check": row_commands()[key]}
        if status not in STATUSES or not all(criterion[k].strip() for k in FIELDS):
            raise ValueError(f"{key} invalid status or empty criterion")
        if not row["evidence"]:
            raise ValueError(f"{key} missing evidence location")
        for name in row["evidence"] + production_paths(row):
            if not (ROOT / name).resolve().is_relative_to(ROOT) or not (ROOT / name).is_file():
                raise ValueError(f"{key} unknown evidence {name}")
        dependencies = row["dependencies"]
        if set(dependencies) - index.keys():
            raise ValueError(f"{key} unknown dependency")
        graph.add(key, *dependencies)
        if status == "accepted":
            if any(index[d]["status"] != "accepted" for d in dependencies):
                raise ValueError(f"{key} unresolved gap or prerequisite")
            check_result(row)
    graph.prepare()
    replay = json.loads(REPLAY.read_bytes())
    check_replay(rows, replay)
    check_withdrawals(rows, replay)
    counts = Counter(r["status"] for r in rows)
    if final and counts["accepted"] != 220:
        raise ValueError(f"only {counts['accepted']} of 220 accepted")
    return {s: counts[s] for s in sorted(STATUSES)}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--final", action="store_true", help="require all native outcomes")
    parser.add_argument("--write-summary", action="store_true", help="write the guide counts from the register")
    parser.add_argument("--record-register", action="store_true",
                        help="record the digest of the reviewed Compact register")
    args = parser.parse_args()
    try:
        if args.record_register:
            record_register()
        counts = validate(json.loads(TABLE.read_bytes()), args.final)
        if args.write_summary:
            write_summary(counts)
        else:
            check_summary(counts)
        print(json.dumps(counts))
    except (OSError, KeyError, TypeError, ValueError, AttributeError) as error:
        raise SystemExit(str(error)) from error
