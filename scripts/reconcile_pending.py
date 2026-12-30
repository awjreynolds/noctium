import difflib
import json
import os
import re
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
        if owner not in writers or name in evidence.SHARED:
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


def committed(revision, path):
    return subprocess.check_output(["git", "show", revision + ":" + path], cwd=ROOT)


def replace_notice(page, before, old, waiting):
    text = before.decode()
    marker = evidence.page_notice(ROOT, page, old, text)
    expected = evidence.page_notice(ROOT, page, waiting, text)
    markers = [line for line in text.splitlines() if line.startswith((evidence.NOTICE, "> Current qualification"))]
    if not marker and not expected and not markers:
        return before
    if not marker or markers != [marker]:
        raise ValueError(f"missing restart notice: {page}")
    return "".join(expected + line[len(marker):] if line.rstrip("\r\n") == marker else line
                   for line in text.splitlines(keepends=True)).encode()


def notices(graph, doc, table, writers, revision, restart):
    pages = graph["R16-pending"]["outputs"][1:]
    if (graph["R16-pending"]["outputs"][0] != evidence.LIST or len(pages) > 50
            or not set(pages) <= set(evidence.read(ROOT / evidence.KEEP)["page"])):
        raise ValueError("unexpected notice inventory")
    old, waiting = (evidence.pending(item["pending"]) for item in (doc, table))
    before, after = {}, {}
    for page in pages:
        original = committed(restart, page)
        prior = old[page]["digest"] if page in old else doc["reviewed"][page]
        if evidence.digest(original) != prior:
            raise ValueError(f"wrong restart page: {page}")
        before[page] = committed(revision, page)
        prepared = writers.get("R12", {}).get("prepared", {}).get(page)
        if prepared is not None:
            if page != "docs/compatibility/native-220.md" or evidence.digest(before[page]) != prepared:
                raise ValueError(f"wrong prepared summary: {page}")
            summary = (rb"The table currently lists [0-9]+ accepted rows?, [0-9]+ open rows? "
                       rb"and [0-9]+ paused rows?\.")
            old_text, old_count = re.subn(summary, b"<native counts>", original)
            new_text, new_count = re.subn(summary, b"<native counts>", before[page])
            if old_count != 2 or new_count != 2 or old_text != new_text:
                raise ValueError("R12 changed text outside its two counts")
        elif before[page] != original:
            raise ValueError(f"page changed since restart: {page}")
        after[page] = replace_notice(page, before[page], old, waiting)
        pin = evidence.digest(after[page])
        if page in waiting:
            waiting[page]["digest"] = pin
        else:
            table["reviewed"][page] = pin
    return before, after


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
    revision = REFRESH["git"]("rev-parse", "HEAD")
    restart = os.environ["NOCTIUM_SDK_RESTART"].split(":")[0]
    if committed(restart, evidence.LIST) != previous:
        raise ValueError("inventory differs from restart")
    table = reconcile(doc, owners, hashes, writers)
    before, after = notices(graph, doc, table, writers, revision, restart)
    evidence.check_table(ROOT, table, proposed=after)
    raw = (json.dumps(table, ensure_ascii=False, indent=2) + "\n").encode()
    request = dict(revision=revision, restart=restart, notices={p: evidence.digest(b) for p, b in after.items()},
                   session=os.environ["NOCTIUM_REFRESH_SESSION"],
                   run=work.name, previous=evidence.digest(previous), table=evidence.digest(raw),
                   writers=expected)
    return raw, request, before, after


def verify(request, approval):
    reader = approval.get("reviewer")
    if not isinstance(reader, str) or not reader.strip() or approval != {
            **request, "decision": "approved", "reviewer": reader}:
        raise ValueError("review must approve this round, writer results and exact pending table")


def verify_result(work, passes, head):
    expected = evidence.digest((json.dumps(passes, indent=2) + "\n").encode())
    previous = subprocess.check_output(["git", "show", head + ":" + evidence.LIST], cwd=ROOT)
    raw, request, before, after = candidate(work, expected, previous)
    verify(request, evidence.read(work / "approval.json"))
    if (request["revision"] != head or (ROOT / evidence.LIST).read_bytes() != raw
            or any((ROOT / page).is_symlink() or (ROOT / page).read_bytes() != data for page, data in after.items())):
        raise ValueError("approved inventory changed before commit")


def main(work):
    target = ROOT / evidence.LIST
    expected = os.environ["NOCTIUM_PENDING_WRITERS"]
    previous = target.read_bytes()
    raw, request, before, after = candidate(work, expected, previous)
    review = work / "review-pins"
    review.mkdir(exist_ok=True)
    (review / "table.json").write_bytes(raw)
    (review / "writers.json").write_bytes(writer_snapshot(work, expected))
    changes = {evidence.LIST: (previous, raw), **{page: (before[page], after[page]) for page in before}}
    (review / "proposed.patch").write_text("".join(
        line for path, (old, new) in changes.items() for line in difflib.unified_diff(
            old.decode().splitlines(True), new.decode().splitlines(True), "a/" + path, "b/" + path)))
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
    if (candidate(work, expected, target.read_bytes()) != (raw, request, before, after)
            or any((ROOT / p).is_symlink() or (ROOT / p).read_bytes() != b for p, b in before.items())):
        raise ValueError("inventory inputs changed during review")
    for path, (old, new) in changes.items():
        if old != new:
            temporary = work / "approved-update"
            temporary.write_bytes(new)
            temporary.replace(ROOT / path)
    evidence.check(ROOT)
    return 0


if __name__ == "__main__":
    sys.exit(main(Path(sys.argv[1])))
