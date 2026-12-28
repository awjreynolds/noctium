"""Check the partition of retained inputs and results before reporting current evidence."""

import argparse
import hashlib
import json
import os
import re
from pathlib import Path
import subprocess
import sys

import evidence_pins

ROOT = Path(__file__).resolve().parents[1]
LIST = "docs/compatibility/pending-evidence.json"
GRAPH = "scripts/evidence-graph.json"
KEEP = "scripts/evidence-keep.json"
SOURCES = ("Noctium", "Noctium.lean", "NoctiumMain.lean", "lakefile.lean", "lake-manifest.json",
           "lean-toolchain", "runtime/src", "runtime/Cargo.toml", "runtime/Cargo.lock", "profiles",
           "sdk/typescript/src", "sdk/node/src")
OPEN = "needs evidence"
TARGET = "profiles/midnight-ledger-10-zkir-4.0.0-rc.2-target.json"
NOTICE = "> Some results on this page are not confirmed for the current target,"


def digest(data):
    return hashlib.sha256(data).hexdigest()


def source_digest(root, revision):
    return digest(subprocess.check_output(
        ["git", "ls-tree", "-r", "-z", revision, "--", *SOURCES], cwd=root))


def unique(items):
    if len(dict(items)) != len(items):
        raise ValueError("duplicate evidence field")
    return dict(items)


def read(path):
    return json.loads(path.read_bytes(), object_pairs_hook=unique)


def missing_readers(root):
    groups = read(root / "scripts/proofs/unchecked-assumptions.json")
    missing = {}
    for reason, rows in groups.items():
        if reason.startswith("needs evidence:"):
            for row in rows:
                theorem, detail = row.split(": ", 1)
                missing.setdefault("theorem:" + theorem, []).append(detail)
    return {name: "\n".join(sorted(details)) for name, details in missing.items()}


def records(root):
    graph = read(root / GRAPH)
    owners = {path: step for step, item in graph.items() for path in item["outputs"] if step != "R16-pending" and path not in ("site/native-counts.json", "site/reviewed.json")}
    owners.update(dict.fromkeys(graph.get("R12", {}).get("prepare", []), "R12"))
    for role, names in read(root / KEEP).items():
        if role != "local only":
            for name in names:
                owners.setdefault(name, "R16-review")
    owners.update(dict.fromkeys(missing_readers(root), "R6-i3"))
    return graph, owners


def pending(entries):
    result = {}
    for item in entries:
        if set(item) != {"record", "step", "reason", "digest"} or not item["reason"].strip():
            raise ValueError("invalid pending record")
        name = item["record"]
        if name in result:
            raise ValueError(f"duplicate pending record {name}")
        result[name] = item
    return result


def partition(owners, steps, hashes, reviewed, entries):
    waiting = pending(entries)
    if unknown := (waiting.keys() | reviewed.keys()) - owners.keys():
        raise ValueError(f"unknown records: {sorted(unknown)}")
    for name, owner in owners.items():
        if name in reviewed:
            if reviewed[name] != hashes[name]:
                raise ValueError(f"reviewed digest changed: {name}")
            if name in waiting:
                raise ValueError(f"current record on pending list: {name}")
            continue
        if name not in waiting:
            raise ValueError(f"unreviewed record missing from pending list: {name}")
        item = waiting[name]
        if item["digest"] != hashes[name]:
            raise ValueError(f"pending record changed: {name}")
        if item["step"] not in steps or owner not in ("R16-review", item["step"]):
            raise ValueError(f"wrong renewal step: {name}")
    return waiting


def check_pins(wrong, waiting):
    """Each pin that does not fit is open under its own name, step and digest. No other pin is open."""
    found = {pin.record: pin for pin in wrong}
    listed = {name: item for name, item in waiting.items() if name.startswith("pin:")}
    if missing := [pin for name, pin in sorted(found.items()) if name not in listed]:
        raise ValueError("\n".join([*map(str, missing), f"{len(missing)} pins do not fit and are not open in {LIST}. "
                                    "Renew each one after its step passed, or list them as open with "
                                    "python3 -B scripts/pending_evidence.py --hold 'REASON'"]))
    if renewed := sorted(listed.keys() - found.keys()):
        raise ValueError(f"these pins fit again, remove them from {LIST} with --hold: {renewed}")
    for name, item in listed.items():
        if item["digest"] != found[name].pinned:
            raise ValueError(f"pending record changed: {name}")
        if item["step"] != found[name].step:
            raise ValueError(f"wrong renewal step: {name}, expected {found[name].step}")


def hold(root, reason):
    if not reason.strip():
        raise ValueError("an open pin needs a reason")
    path = root / LIST
    doc = read(path)
    wrong = {pin.record: pin for pin in evidence_pins.scan(root)[0]}
    kept = [item for item in doc["pending"] if not item["record"].startswith("pin:") or item["record"] in wrong]
    known = {item["record"] for item in kept}
    added = [{"record": name, "step": pin.step, "reason": reason, "digest": pin.pinned}
             for name, pin in sorted(wrong.items()) if name not in known]
    print(*(item["record"] for item in added), sep="\n")
    print(f"{len(added)} pins added, {len(doc['pending']) - len(kept)} removed")
    path.write_text(json.dumps({**doc, "pending": kept + added}, ensure_ascii=False, indent=2) + "\n")


def growth(previous, waiting, same_sources):
    added = {name for name in waiting.keys() - previous.keys() if not name.startswith("pin:")}
    if same_sources and added:
        raise ValueError(f"pending evidence grew without a source change: {sorted(added)}")


def require_current(waiting, references, consumer):
    for name in references:
        if name in waiting:
            raise ValueError(f"{consumer} credits {name}, which needs evidence from {waiting[name]['step']}")


def theorem_references(text, waiting):
    return {name for name in waiting if name.startswith("theorem:") and name.removeprefix("theorem:") in text}


def check_reviewed_records(root, reviewed, missing):
    for name in reviewed:
        if name.endswith(".json"):
            require_current(missing, theorem_references((root / name).read_text(), missing), name)


def references(root, page, waiting, text=None):
    if text is None:
        text = (root / page).read_text()
    names = theorem_references(text, waiting)
    for link in re.findall(r"\]\(([^)# ]+)", text):
        if ":" not in link:
            name = os.path.normpath(os.path.join(os.path.dirname(page), link))
            if name in waiting and not name.endswith(".md"):
                names.add(name)
    return names


def notice(page):
    target = read(ROOT / TARGET)
    link = os.path.relpath(LIST, os.path.dirname(page))
    return (f"{NOTICE} Ledger {target['ledger']} with ZKIR {target['zkir']}. They were recorded with an "
            f"earlier compiler build or an earlier Midnight version, or still need a review. "
            f"The version of a result is known only where the page names it. "
            f"The [open list]({link}) names each one.")


def page_notice(root, page, waiting, text):
    steps = {waiting[name]["step"] for name in references(root, page, waiting, text)}
    if page in waiting:
        steps.add(waiting[page]["step"])
    return notice(page) if steps else ""


def check_pages(root, pages, waiting, proposed=None):
    for page in pages:
        text = proposed[page].decode() if proposed and page in proposed else (root / page).read_text()
        expected = page_notice(root, page, waiting, text)
        markers = [line for line in text.splitlines() if line.startswith((NOTICE, "> Current qualification"))]
        if markers != ([expected] if expected else []):
            raise ValueError(f"{page}: missing or stale evidence notice")


def check_credit(waiting, rows, gates):
    for row in rows:
        if row["status"] == "accepted":
            require_current(waiting, ["docs/compatibility/native-220-replay.json", row["result"]["record"],
                                      *row["evidence"]], row["id"])
    for gate in gates:
        require_current(waiting, gate["evidence"], f"{gate['operation']} {gate['gate']}: {gate['claim']}")


def check(root, base=None):
    return check_table(root, read(root / LIST), base)


def check_table(root, doc, base=None, *, proposed=None):
    if set(doc) != {"sources", "reviewed", "pending"} or doc["sources"] != source_digest(root, "HEAD"):
        raise ValueError("review the evidence inventory for the changed sources")
    graph, owners = records(root)
    missing = missing_readers(root)
    hashes = {name: digest(missing[name].encode() if name in missing else (root / name).read_bytes())
              for name in owners}
    if proposed:
        hashes.update({name: digest(raw) for name, raw in proposed.items()})
    if credited := missing.keys() & doc["reviewed"].keys():
        raise ValueError(f"unchecked theorem marked current: {sorted(credited)}")
    waiting = pending(doc["pending"])
    check_pins(evidence_pins.scan(root)[0], waiting)
    partition(owners, graph, hashes, doc["reviewed"],
              [item for item in doc["pending"] if not item["record"].startswith("pin:")])
    check_reviewed_records(root, doc["reviewed"], {name: waiting[name] for name in missing})
    if base:
        prior = subprocess.check_output(["git", "ls-tree", base, "--", LIST], cwd=root)
        if prior:
            previous = json.loads(subprocess.check_output(["git", "show", f"{base}:{LIST}"], cwd=root),
                                  object_pairs_hook=unique)
            growth(pending(previous["pending"]), waiting, source_digest(root, base) == doc["sources"])
    check_credit(waiting, read(root / "docs/compatibility/native-220.json")["rows"],
                 read(root / "docs/development/sdk-gate-records.json")["records"])
    check_pages(root, read(root / KEEP)["page"], waiting, proposed)
    return waiting


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--base")
    parser.add_argument("--hold", metavar="REASON", help="list each pin that does not fit as open, drop renewed ones")
    args = parser.parse_args()
    try:
        if args.hold is not None:
            hold(ROOT, args.hold)
        waiting = check(ROOT, args.base)
    except (OSError, ValueError, subprocess.SubprocessError) as error:
        sys.exit(str(error))
    for path, item in sorted(waiting.items()):
        print(f"{path}: {OPEN} ({item['step']})")
