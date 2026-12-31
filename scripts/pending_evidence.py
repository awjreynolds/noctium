"""Check the partition of retained inputs and results before reporting current evidence."""

import argparse
import hashlib
import json
import os
import re
from pathlib import Path
import subprocess
import sys

import evidence_hosted
import evidence_pins
from evidence_overlap import commands

ROOT = Path(__file__).resolve().parents[1]
LIST = "docs/compatibility/pending-evidence.json"
GRAPH = "scripts/evidence-graph.json"
KEEP = "scripts/evidence-keep.json"
BUILD = ("Noctium", "Noctium.lean", "NoctiumMain.lean", "lakefile.lean", "lake-manifest.json",
         "lean-toolchain", "runtime/src", "runtime/Cargo.toml", "runtime/Cargo.lock", "profiles")
SOURCES = (*BUILD, "sdk/typescript/src", "sdk/node/src")
SINGLE = ("pin:", "run:")
EXAMPLE = re.compile(r"--example[ =]([\w-]+)")
SHARED = frozenset(("docs/compatibility/proof-export-pins.json", "docs/compatibility/runtime-suites.json",
                    "scripts/code_rules/known-hits.json"))
OPEN = "needs evidence"
TARGET = "profiles/midnight-ledger-10-zkir-4.0.0-rc.2-target.json"
NOTICE = "> Some results on this page are not confirmed for the current target,"


def digest(data):
    return hashlib.sha256(data).hexdigest()


def same_sources(root, base):
    """Tell whether the commit has the compiler, runtime and SDK sources of the base."""
    return not evidence_pins.git(root, "diff", "--name-only", base, "HEAD", "--", *SOURCES)


unique = evidence_pins.unique
parse = evidence_pins.parse


def read(path):
    return parse(path.read_bytes())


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
    if other := sorted(name for name in owners if not name.startswith("theorem:") and os.path.normpath(name) != name):
        raise ValueError(f"write each path from the root of the repository, without . or ..: {other}")
    return graph, owners


def pending(entries):
    result = {}
    for item in entries:
        if set(item) | {"digest"} != {"record", "step", "reason", "digest"} or not item["reason"].strip():
            raise ValueError("invalid pending record")
        name = item["record"]
        if name in result:
            raise ValueError(f"duplicate pending record {name}")
        result[name] = item
    return result


def partition(owners, steps, hashes, reviewed, entries):
    """Compare every owned record with the list. A shared list, which many changes edit, is always open without a digest."""
    waiting = pending(entries)
    if wrong := sorted(SHARED & reviewed.keys()):
        raise ValueError(f"a shared list is always open and never reviewed: {wrong}")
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
        if name in SHARED and "digest" in item:
            raise ValueError(f"a shared list has no digest: {name}")
        if name not in SHARED and item.get("digest") != hashes[name]:
            raise ValueError(f"pending record changed: {name}")
        if item["step"] not in steps or owner not in ("R16-review", item["step"]):
            raise ValueError(f"wrong renewal step: {name}")
    return waiting


def opened(entries):
    return [item["record"] for item in entries if item["record"].startswith("pin:")]


def check_pins(pins, waiting):
    """Each pin that needs work is open under its own name, step and digest. A broken pin can never be open."""
    if broken := [str(pin) for pin in pins.wrong.values() if pin.state == "broken"]:
        raise ValueError("\n".join([*sorted(broken), f"{len(broken)} pins are broken. Repair them, they cannot be open"]))
    found = {pin.record: pin for pin in pins.wrong.values()}
    listed = {name: item for name, item in waiting.items() if name.startswith("pin:")}
    if missing := [pin for name, pin in sorted(found.items()) if name not in listed]:
        raise ValueError("\n".join([*map(str, missing), f"{len(missing)} pins need a run and are not open in {LIST}. "
                                    "Renew each one after its step passed, or list them as open with "
                                    "python3 -B scripts/pending_evidence.py --base REV --hold 'REASON'"]))
    for name, item in listed.items():
        holder, path, _ = evidence_pins.named(name)
        step = found[name].step if name in found else pins.steps.owner(holder, path)
        if "digest" not in item:
            raise ValueError(f"pending record changed: {name}")
        if name not in found and (item["digest"] not in pins.bound.get((holder, path), ()) or pins.verified(step)):
            raise ValueError(f"{name} does not name an open pin of this checkout, remove it from {LIST} with --hold")
        if not item["digest"].startswith(name.rpartition("@")[2]) or name in found and (
                item["digest"] != found[name].pinned):
            raise ValueError(f"pending record changed: {name}")
        if item["step"] != step:
            raise ValueError(f"wrong renewal step: {name}, expected {step}")


def unchanged(pins, step, revision):
    """Tell whether a step has the compiler, the runtime, the commands and the programs that it had at a revision."""
    reads = pins.steps.reads
    driver = evidence_pins.git(pins.root, "show", f"{revision}:{evidence_pins.DRIVER}").decode()
    text = reads.command_text(step)
    names = reads.names(text) | {f"{name}.rs" for name in EXAMPLE.findall(text)}
    folders = tuple(f"runtime/examples/{name}/" for name in EXAMPLE.findall(text))
    changed = evidence_pins.git(pins.root, "diff", "--name-only", "--no-renames", "-z", revision).decode().split("\0")
    return commands(driver).get(step) == reads.commands.get(step) and not any(
        name in BUILD or name.startswith((*(f"{part}/" for part in BUILD), *folders)) or Path(name).name in names
        for name in changed if name)


def behind(reviewed, owners):
    """Return the reviewed records that each step made, with their digests."""
    found = {}
    for name, pin in reviewed.items():
        if owners.get(name, "R16-review") != "R16-review":
            found.setdefault(owners[name], {})[name] = pin
    return found


def uncertain(reviewed, owners, waiting):
    """Return the open records together with each reviewed record of an open step. None of them can be credited."""
    return waiting | {name: waiting[f"run:{step}"] for step, rows in behind(reviewed, owners).items()
                      if f"run:{step}" in waiting for name in rows}


def renewed_before(pins, step, names):
    """Tell whether a record got its present bytes before the last change of the inputs of its step."""
    log = evidence_pins.git(pins.root, "log", "--format=%x00%H", "--name-only", "--", *names).decode()
    commits = {}
    for part in log.split("\0")[1:]:
        commit, *paths = part.split()
        for path in paths:
            commits.setdefault(path, commit)
    return any(not unchanged(pins, step, commit) for commit in set(commits.values()))


def recorded_run(root, step):
    """Return the commit of the recorded run of a step, or None."""
    runs = read(root / evidence_pins.RUNS) if (root / evidence_pins.RUNS).is_file() else {}
    return runs.get(step, {}).get("commit")


def open_steps(pins, doc, owners, base=None):
    """Return each step that changed since its reviewed records were made and has no run since, with their number."""
    revision = base or "HEAD"
    previous = listing(pins.root, revision)
    listed = {item["record"] for item in [*previous["pending"], *doc["pending"]]}
    before = previous.get("reviewed", {})
    found = {}
    for step, rows in sorted(behind(doc["reviewed"], owners).items()):
        run = recorded_run(pins.root, step)
        ran = run and pins.matches(step, run) and unchanged(pins, step, run) and not pins.hosted_problem(step)
        fresh = [name for name, pin in rows.items() if before.get(name) != pin]
        if ran and pins.verified(step) or not (
                f"run:{step}" in listed or run and not ran or not unchanged(pins, step, revision)
                or fresh and renewed_before(pins, step, fresh)):
            continue
        found[f"run:{step}"] = len(rows)
    return found


def not_shown(name, count):
    return (f"{name}: {count} records of {name.removeprefix('run:')} are listed as reviewed, but not shown for the "
            "present compiler, runtime and programs")


def check_steps(steps, waiting, hosted=None):
    """Each step that needs a run is open once."""
    listed = {name: item for name, item in waiting.items() if name.startswith("run:")}
    if missing := [not_shown(name, count) for name, count in steps.items() if name not in listed]:
        missing += [text for name, text in (hosted or {}).items() if text and f"run:{name}" in steps]
        raise ValueError("\n".join([*missing, f"{len(steps.keys() - listed)} steps need a run and are not open in {LIST}. "
                                    "Run each one with python3 -B scripts/refresh-evidence.py --touched HEAD --step STEP "
                                    "and record it with python3 -B scripts/pending_evidence.py --renew STEP, or list "
                                    "them as open with "
                                    "python3 -B scripts/pending_evidence.py --base REV --hold 'REASON'"]))
    for name, item in listed.items():
        if name not in steps:
            raise ValueError(f"{name} does not name an open step of this checkout, remove it from {LIST} with --hold")
        if name != f"run:{item['step']}" or "digest" in item:
            raise ValueError(f"wrong entry {name}. Remove it and write it again with --hold")


def listing(root, revision):
    """Return the open list of a revision. A revision without one has nothing open."""
    if not subprocess.check_output(["git", "ls-tree", revision, "--", LIST], cwd=root):
        return {"pending": []}
    return parse(subprocess.check_output(["git", "show", f"{revision}:{LIST}"], cwd=root))


def scan(root, base, entries=()):
    """Read the pins. Without a base, the open entries say which renewed pins still wait for a run."""
    revision = base or "HEAD"
    return evidence_pins.scan(root, revision, {*opened(listing(root, revision)["pending"]), *opened(entries)})


def inserted(kept, added):
    """Put each new entry behind the nearest smaller name, so that two branches seldom write at one place."""
    entries = list(kept)
    for item in added:
        smaller = [(other["record"], i + 1) for i, other in enumerate(entries) if other["record"] < item["record"]]
        entries.insert(max(smaller, default=("", 0))[1], item)
    return entries


def hold(root, reason, base=None):
    """List each pin and each step that needs work as open. An entry leaves the list only when it needs nothing."""
    if not reason.strip():
        raise ValueError("an open pin needs a reason")
    path = root / LIST
    doc = read(path)
    pins = scan(root, base, doc["pending"])
    wrong = {pin.record: pin for pin in pins.wrong.values() if pin.state != "broken"}
    steps = open_steps(pins, doc, records(root)[1], base)
    kept = [item for item in doc["pending"]
            if not item["record"].startswith(SINGLE) or item["record"] in wrong or item["record"] in steps]
    known = {item["record"] for item in kept}
    added = [{"record": name, "step": pin.step, "reason": reason, "digest": pin.pinned}
             for name, pin in sorted(wrong.items()) if name not in known]
    added += [{"record": name, "step": name.removeprefix("run:"), "reason": reason} for name in steps
              if name not in known]
    print(*(item["record"] for item in added), sep="\n")
    print(f"{len(added)} entries added, {len(doc['pending']) - len(kept)} removed")
    path.write_text(json.dumps({**doc, "pending": inserted(kept, added)}, ensure_ascii=False, indent=2) + "\n")


def passed_run(pins, step):
    root = pins.root
    head = evidence_pins.git(root, "rev-parse", "HEAD").decode().strip()
    fallback = stale = None
    for folder in ("evidence-refresh", "evidence-touch"):
        path = root / "build/experiments" / folder / f"{step}.json"
        try:
            saved = read(path)
            commit = saved["proofHead"]
            log = (path.parent / saved["log"]).read_bytes()
            if (saved.get("open") or digest(log) != saved["sha256"]
                    or log.splitlines()[-1:] != [f"completed {step}".encode()]
                    or saved["pass"] != evidence_pins.pass_receipt(step, commit, saved["sha256"])):
                continue
        except (OSError, KeyError, TypeError, ValueError):
            continue
        if not pins.matches(step, commit):
            stale = commit
        elif commit == head:
            return saved
        else:
            fallback = saved
    if fallback:
        return fallback
    if stale:
        raise ValueError(f"a pin or a pinned file of {step} changed after its run at {stale}")
    raise ValueError(f"no passed run of {step} in this checkout: python3 -B scripts/refresh-evidence.py --touched HEAD "
                     f"--step {step}")


def renew(root, step):
    """Record that the last passed run of a step had exactly the pins and pinned files of this checkout."""
    pins = evidence_pins.Pins(root)
    if step not in pins.graph:
        raise ValueError(f"unknown step {step}")
    if stale := [str(pin) for pin in pins.wrong.values() if pin.step == step]:
        raise ValueError("\n".join([*stale, f"{step} still has pins that do not fit"]))
    saved = passed_run(pins, step)
    receipt = evidence_pins.pass_path(root, step)
    receipt.parent.mkdir(parents=True, exist_ok=True)
    receipt.write_text(json.dumps(saved["pass"], indent=2) + "\n")
    path = root / evidence_pins.RUNS
    runs = read(path) if path.is_file() else {}
    runs[step] = {"commit": saved["proofHead"], "log": saved["sha256"], "pins": pins.state(step)}
    path.write_text(json.dumps(dict(sorted(runs.items())), indent=2) + "\n")
    print(f"{step} passed at {saved['proofHead']} with these pins, recorded in {evidence_pins.RUNS}")


def renew_hosted(root, step, run):
    """Record a hosted run of a step. Its artifact comes from GitHub and its receipts are read against it."""
    row = evidence_hosted.take(root, step, run)
    pins = evidence_pins.Pins(root)
    if stale := [str(pin) for pin in pins.wrong.values() if pin.step == step]:
        raise ValueError("\n".join([*stale, f"{step} still has pins that do not fit"]))
    path = root / evidence_pins.RUNS
    runs = read(path) if path.is_file() else {}
    runs[step] = row | {"pins": pins.state(step)}
    path.write_text(json.dumps(dict(sorted(runs.items())), indent=2) + "\n")
    evidence_pins.pass_path(root, step).unlink(missing_ok=True)
    outputs = pins.graph[step]["outputs"]
    doc = read(root / LIST)
    doc["reviewed"] = dict(sorted({**doc["reviewed"], **{name: digest((root / name).read_bytes()) for name in outputs}}.items()))
    doc["pending"] = [item for item in doc["pending"] if item["record"] not in outputs]
    (root / LIST).write_text(json.dumps(doc, ensure_ascii=False, indent=2) + "\n")
    print(f"{step} passed in hosted run {run} at {row['commit']}, recorded in {evidence_pins.RUNS}")


def growth(previous, waiting, unchanged_sources):
    added = {name for name in waiting.keys() - previous.keys() if not name.startswith(SINGLE)}
    if unchanged_sources and added:
        raise ValueError(f"pending evidence grew without a source change: {sorted(added)}")


def check_owners(root, previous, owners):
    """A record of the base that is still on disk keeps an owner."""
    known = {item["record"] for item in previous.get("pending", ())} | set(previous.get("reviewed", ()))
    if lost := sorted(name for name in known - owners.keys() if (root / name).is_file()):
        raise ValueError(f"these records are still here, but no step owns them: {lost}. Delete the file, name it in "
                         f"the outputs of a step in {GRAPH}, or give it a role in {KEEP}, and list it as open")


def require_reviewed(reviewed, waiting, references, consumer):
    """Only a record of the reviewed inventory can be credited, under the path that the inventory has."""
    require_current(waiting, references, consumer)
    if unknown := sorted(set(references) - set(reviewed)):
        raise ValueError(f"{consumer} credits {unknown}, which {LIST} does not list as reviewed under this path. "
                         f"Add a new record to {GRAPH} or {KEEP}, and review it after a run of its step")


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
    for link in re.findall(r"(?:\]\(|^ {0,3}\[[^\]]+\]:\s*<?)([^)#\s>]+)", text, re.M):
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
            raise ValueError(f"{page}: missing or stale evidence notice. "
                             + (f"Write this line and renew the digest of the page:\n{expected}" if expected else
                                "Remove the notice and renew the digest of the page"))


def check_credit(reviewed, waiting, rows, gates):
    for row in rows:
        if row["status"] == "accepted":
            require_reviewed(reviewed, waiting, ["docs/compatibility/native-220-replay.json",
                                                 row["result"]["record"], *row["evidence"]], row["id"])
    for gate in gates:
        require_reviewed(reviewed, waiting, gate["evidence"], f"{gate['operation']} {gate['gate']}: {gate['claim']}")


def check(root, base=None):
    return check_table(root, read(root / LIST), base)


def check_table(root, doc, base=None, *, proposed=None):
    waiting = pending(doc.get("pending", ()))
    if base:
        evidence_hosted.check_new(root, base)
    problems = []
    pins = scan(root, base, doc["pending"])
    try:
        check_pins(pins, waiting)
    except ValueError as error:
        problems.append(str(error))
    if set(doc) != {"reviewed", "pending"}:
        problems.append(f"{LIST} has only the parts reviewed and pending, remove {sorted(set(doc) - {'reviewed', 'pending'})}")
    if problems:
        raise ValueError("\n".join(problems))
    graph, owners = records(root)
    missing = missing_readers(root)
    hashes = {name: digest(missing[name].encode() if name in missing else (root / name).read_bytes())
              for name in owners}
    if proposed:
        hashes.update({name: digest(raw) for name, raw in proposed.items()})
    if credited := missing.keys() & doc["reviewed"].keys():
        raise ValueError(f"unchecked theorem marked current: {sorted(credited)}")
    partition(owners, graph, hashes, doc["reviewed"],
              [item for item in doc["pending"] if not item["record"].startswith(SINGLE)])
    check_steps(open_steps(pins, doc, owners, base), waiting, pins.hosted)
    unsure = uncertain(doc["reviewed"], owners, waiting)
    check_reviewed_records(root, doc["reviewed"], {name: waiting[name] for name in missing})
    if base:
        previous = listing(root, base)
        check_owners(root, previous, owners)
        growth(pending(previous["pending"]), waiting, same_sources(root, base))
    check_credit(doc["reviewed"], unsure, read(root / "docs/compatibility/native-220.json")["rows"],
                 read(root / "docs/development/sdk-gate-records.json")["records"])
    check_pages(root, read(root / KEEP)["page"], unsure, proposed)
    return waiting


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--base")
    parser.add_argument("--hold", metavar="REASON", help="list each pin and step that needs a run as open")
    parser.add_argument("--renew", metavar="STEP", help="record the last passed run of a step for its renewed pins")
    parser.add_argument("--run", metavar="NUMBER", type=int, help="with --renew, take this run of long-checks.yml on GitHub")
    args = parser.parse_args()
    if args.run and not args.renew:
        parser.error("--run needs --renew STEP")
    try:
        if args.renew and args.run:
            renew_hosted(ROOT, args.renew, args.run)
            return
        if args.renew:
            renew(ROOT, args.renew)
            return
        if args.hold is not None:
            hold(ROOT, args.hold, args.base)
        waiting = check(ROOT, args.base)
        counts = {step: len(rows) for step, rows in behind(read(ROOT / LIST)["reviewed"], records(ROOT)[1]).items()}
    except (OSError, ValueError, subprocess.SubprocessError) as error:
        sys.exit(str(error))
    for path, item in sorted(waiting.items()):
        print(not_shown(path, counts[item["step"]]) if path.startswith("run:") else f"{path}: {OPEN} ({item['step']})")


if __name__ == "__main__":
    main()
