import difflib
import json
import os
from pathlib import Path
import runpy
import subprocess
import sys
import time

import pending_evidence as evidence

ROOT = evidence.ROOT
REFRESH = runpy.run_path(str(ROOT / "scripts/refresh-evidence.py"))


def reconcile(doc, owners, hashes, writers):
    waiting = evidence.pending(doc["pending"])
    reviewed = doc["reviewed"].copy()
    for result in writers.values():
        for path, value in result["prepared"].items():
            if owners[path] not in writers:
                if path not in waiting or hashes[path] != value:
                    raise ValueError(f"unverified prepared record: {path}")
                waiting[path] = dict(waiting[path], digest=value)
    for name, owner in owners.items():
        if owner not in writers:
            continue
        if name in reviewed:
            if writers[owner]["open"] and reviewed[name] != hashes[name]:
                raise ValueError(f"changed reviewed record with open prerequisites: {name}")
            reviewed[name] = hashes[name]
        elif name in waiting:
            row = waiting[name]
            reason = f"No completed run of {owner} on the current compiler and runtime. Retained for comparison only."
            if row["step"] == owner and row["reason"] == reason and not writers[owner]["open"]:
                reviewed[name] = hashes[name]
                del waiting[name]
            else:
                waiting[name] = dict(row, digest=hashes[name])
    return {**doc, "reviewed": dict(sorted(reviewed.items())), "pending": list(waiting.values())}


def writer_snapshot(work, expected):
    raw = (work / "writers.json").read_bytes()
    if evidence.digest(raw) != expected:
        raise ValueError("writer list differs from the current scheduler passes")
    return raw


def candidate(work, expected, previous):
    graph, owners = evidence.records(ROOT)
    snapshot = writer_snapshot(work, expected)
    writers = json.loads(snapshot, object_pairs_hook=evidence.unique)
    for name, result in writers.items():
        node = graph[name]
        if not node["outputs"] or node.get("not_run") or name == "R16-pending":
            raise ValueError(f"ineligible inventory writer: {name}")
        checkpoint = REFRESH["STATE"] / (name + ".json")
        saved = evidence.read(checkpoint)
        log = REFRESH["STATE"] / saved["log"]
        if (log.parent.parent != REFRESH["STATE"] or log.name != "step.log"
                or saved["inputs"] != result["inputs"] or log.parent.name != result["work"]
                or (REFRESH["STATE"] / (name + ".pending")).exists()
                or log.parent.resolve() != checkpoint.with_suffix(".current").resolve()
                or saved["sha256"] != result["log"] or evidence.digest(log.read_bytes()) != result["log"]
                or saved["session"] != REFRESH["digest"](os.environ["NOCTIUM_REFRESH_SESSION"])
                or saved["outputs"] != result["outputs"] or saved["open"] != result["open"]):
            raise ValueError(f"changed writer checkpoint: {name}")
        if set(result["prepared"]) != set(node.get("prepare", [])):
            raise ValueError(f"wrong prepared inventory: {name}")
        if result["outputs"] != REFRESH["paths_digest"](node["outputs"]):
            raise ValueError(f"changed writer output: {name}")
    doc = json.loads(previous, object_pairs_hook=evidence.unique)
    prepared = {p for result in writers.values() for p in result["prepared"]}
    hashes = {p: evidence.digest((ROOT / p).read_bytes()) for p, owner in owners.items()
              if owner in writers or p in prepared}
    table = reconcile(doc, owners, hashes, writers)
    evidence.check_table(ROOT, table)
    raw = (json.dumps(table, ensure_ascii=False, indent=2) + "\n").encode()
    request = dict(revision=REFRESH["git"]("rev-parse", "HEAD"), session=os.environ["NOCTIUM_REFRESH_SESSION"],
                   run=work.name, previous=evidence.digest(previous), table=evidence.digest(raw),
                   writers=expected)
    return raw, request


def verify(request, approval):
    reader = approval.get("reviewer")
    if not isinstance(reader, str) or not reader.strip() or approval != {
            **request, "decision": "approved", "reviewer": reader}:
        raise ValueError("review must approve this round, writer results and exact pending table")


def verify_result(work, passes, head):
    expected = evidence.digest((json.dumps(passes, indent=2) + "\n").encode())
    previous = subprocess.check_output(["git", "show", head + ":" + evidence.LIST], cwd=ROOT)
    raw, request = candidate(work, expected, previous)
    verify(request, evidence.read(work / "approval.json"))
    if request["revision"] != head or (ROOT / evidence.LIST).read_bytes() != raw:
        raise ValueError("approved inventory changed before commit")


def main(work):
    target = ROOT / evidence.LIST
    expected = os.environ["NOCTIUM_PENDING_WRITERS"]
    previous = target.read_bytes()
    raw, request = candidate(work, expected, previous)
    review = work / "review-pins"
    review.mkdir(exist_ok=True)
    (review / "table.json").write_bytes(raw)
    (review / "writers.json").write_bytes(writer_snapshot(work, expected))
    (review / "proposed.patch").write_text("".join(difflib.unified_diff(
        previous.decode().splitlines(True), raw.decode().splitlines(True),
        "a/" + evidence.LIST, "b/" + evidence.LIST)))
    REFRESH["save"](review / "request.json", request)
    print("REVIEW pending inventory", request["table"], flush=True)
    approval = work / "approval.json"
    wait = os.getenv("NOCTIUM_WAIT_FOR_PENDING_REVIEW") == "1"
    deadline = time.monotonic() + 3600
    while not approval.exists():
        if not wait or time.monotonic() >= deadline:
            return 78
        time.sleep(2)
    if time.monotonic() >= deadline:
        return 78
    verify(request, evidence.read(approval))
    if candidate(work, expected, target.read_bytes()) != (raw, request):
        raise ValueError("inventory inputs changed during review")
    temporary = work / "approved-table.json"
    temporary.write_bytes(raw)
    temporary.replace(target)
    evidence.check(ROOT)
    return 0


if __name__ == "__main__":
    sys.exit(main(Path(sys.argv[1])))
