#!/usr/bin/env python3
"""Join another branch, origin/next by default, and write the digests of the pages again.

Each side must have read its own pages: its site builds and its page digests fit. Then a page that both
sides changed in different paragraphs was read in every part. The join is undone, and nothing is guessed,
when a page was not read, when both sides changed the same paragraph in two ways, when another file
conflicts, or when the join lost a test of one side or the workflow step of a test file.

A program or a list that people write also gets the digest of its joined text, when git joined it, each side only
wrote the digest of its own version, and no step makes it. An entry that one side opened is refused.

When the digest of the files below the published theorems conflicts, the join takes the other side's line and
says in its last line that the record is stale. The list of these theorems may then conflict in fingerprints.

  join-next.py --lost REV [--since BASE]

This looks for lost tests only, for a join by hand: in REV when it is a join, and in each join between BASE and
REV. A test that the other side removed is not lost. A join that drops a test on purpose has the line
`Removes-test: FILE TEST` in its message or in the message of a later commit, one line for each test. It does not
compare the content of shell scripts, does not see a step that runs Rust tests, and takes a step that only
mentions a test file for one that runs it.
"""
import argparse
import difflib
import json
from pathlib import Path
import re
import runpy
import subprocess
import sys
import tempfile

import lost_tests
import pending_evidence

LIST = pending_evidence.LIST
SITE = "site/reviewed.json"
BUILD = "scripts/build-site.py"
SHOWN = ("site/", "docs/assets/", BUILD, "tests/guide-cases/")
RECORD = "docs/review/published-statements.json"
REVIEW = "R16-review"
SOURCES = "docs/review/published-sources.txt"
WRITTEN = ("docs/review/core-promises.txt", "tests/compact/comparisons.json")
STALE = (f"STALE RECORD {SOURCES}: before you push, run "
         "python3 -B scripts/proofs/published-statements.py --write and commit what it writes")


class Refused(Exception):
    pass


def git(root, *arguments, check=True):
    done = subprocess.run(["git", "-c", "rerere.enabled=false", *arguments], cwd=root, capture_output=True, text=True)
    if check and done.returncode:
        raise Refused(f"git {arguments[0]} failed: {(done.stderr or done.stdout).strip()}")
    return done.stdout


def pages(table):
    """Return the digest of each page that the list names, read or open."""
    rows = dict(table["reviewed"]) | {row["record"]: row.get("digest") for row in table["pending"]}
    return {name: value for name, value in rows.items() if name.endswith(".md")}


def unread(root, revision):
    """Return the pages of one side that differ from their digest."""
    with tempfile.TemporaryDirectory() as folder:
        copy = Path(folder).resolve() / "side"
        git(root, "worktree", "add", "--quiet", "--detach", str(copy), revision)
        try:
            table = json.loads((copy / LIST).read_text())
            wrong = [f"{name} has another digest in {LIST}" for name, value in pages(table).items()
                     if value != pending_evidence.digest((copy / name).read_bytes())]
            built = subprocess.run([sys.executable, "-B", BUILD], cwd=copy, capture_output=True, text=True)
            return wrong + (built.stderr.strip().splitlines()[-1:] if built.returncode else [])
        finally:
            git(root, "worktree", "remove", "--force", str(copy))


def touched(old, new):
    """Return each block that a side changed or added text after, with what it did there."""
    found = {}
    for kind, start, stop, first, last in difflib.SequenceMatcher(None, old, new, autojunk=False).get_opcodes():
        if kind == "equal":
            continue
        keys = [("added text after", max(start - 1, 0))] if kind == "insert" else [
            ("changed", index) for index in range(start, stop)]
        for key in keys:
            found.setdefault(key, set()).add((start, stop, tuple(new[first:last])))
    return found


def same_blocks(root, base, sides):
    """Name each paragraph of a page, or of a file that shapes the site, that the sides changed in two ways."""
    changed = [set(git(root, "diff", "--name-only", "--no-renames", "-z", base, side).split("\0")) - {""} for side in sides]
    for name in sorted(changed[0] & changed[1] - {LIST, SITE}):
        if name.endswith(".md") or name.startswith(SHOWN):
            old, *new = (re.split(r"\n\s*\n", git(root, "show", f"{side}:{name}", check=False))
                         for side in (base, *sides))
            ours, theirs = (touched(old, side) for side in new)
            for what, index in sorted(key for key in ours.keys() & theirs.keys() if ours[key] != theirs[key]):
                yield f'{name}: both sides {what} "{old[index].strip()[:60]}"'


def only_digests(root, name, rows, sides):
    """Tell whether both sides only wrote the digest of their own version of a file."""
    if None in rows:
        return False
    old, *new = (row if isinstance(row, dict) else {"digest": row} for row in rows)
    return old.get("step", REVIEW) == REVIEW and all(
        {**row, "digest": None} == {**old, "digest": None}
        and row.get("digest") == pending_evidence.digest(git(root, "show", f"{side}:{name}", check=False).encode())
        for row, side in zip(new, sides))


def renewable(root, tables, sides):
    """Return the files that people write, that git joined and for which both sides only wrote a new digest."""
    found = set()
    for name in tables[1].keys() & tables[2].keys():
        rows = [table.get(name) for table in tables]
        changed = rows[1] != rows[2] and rows[0] not in rows[1:]
        if changed and not name.endswith(".md") and only_digests(root, name, rows, sides):
            found.add(name)
    if not found:
        return found
    programs = pending_evidence.read(root / pending_evidence.KEEP)["pin owner"]
    owners = pending_evidence.records(root)[1]
    return {name for name in found & {*WRITTEN, *programs} if owners.get(name) == REVIEW}


def joined(old, ours, theirs, files):
    """Join two tables by name. Only the digest of a page or of these files may differ, the caller writes it again."""
    result = {}
    for name in [*theirs, *(name for name in ours if name not in theirs)]:
        before, here, there = (table.get(name) for table in (old, ours, theirs))
        value = there if here in (before, there) else here
        if before not in (here, there) and here != there:
            rest = [isinstance(row, dict) and {**row, "digest": None} for row in (here, there)]
            if not (name.endswith(".md") or name in files) or None in (here, there) or rest[0] != rest[1]:
                raise Refused(f"{LIST}: both sides changed {name}")
        if value is not None:
            result[name] = value
    return result


def write_list(root, base, sides):
    tables = [json.loads(git(root, "show", f"{revision}:{LIST}")) for revision in (base, *sides)]
    read = [table["reviewed"] for table in tables]
    waiting = [{row["record"]: row for row in table["pending"]} for table in tables]
    files = [renewable(root, part, sides) for part in (read, waiting)]
    reviewed, pending = (joined(*part, names) for part, names in zip((read, waiting), files))
    for name in {*pages({"reviewed": reviewed, "pending": pending.values()}), *files[0], *files[1]}:
        if name in reviewed:
            reviewed[name] = pending_evidence.digest((root / name).read_bytes())
        else:
            pending[name] = {**pending[name], "digest": pending_evidence.digest((root / name).read_bytes())}
    known = {row["record"] for row in tables[2]["pending"]}
    rows = pending_evidence.inserted([row for name, row in pending.items() if name in known],
                                     [pending[name] for name in sorted(pending.keys() - known)])
    table = {**tables[2], "reviewed": dict(sorted(reviewed.items())), "pending": rows}
    (root / LIST).write_text(json.dumps(table, ensure_ascii=False, indent=2) + "\n")


def write_record(root, base, sides):
    """Join the published theorems, taking their fingerprint and refusing two changes of anything else."""
    old, ours, theirs = ({row["name"]: row for row in json.loads(git(root, "show", f"{side}:{RECORD}"))["theorems"]}
                         for side in (base, *sides))
    rows, faults = [], []
    for name in [*theirs, *(name for name in ours if name not in theirs)]:
        before, here, there = (table.get(name) for table in (old, ours, theirs))
        was, mine, other = (row and {**row, "fingerprint": None} for row in (before, here, there))
        if mine != other and was not in (mine, other):
            fields = [key for key in ("statement", "axioms", "premises")
                      if (mine or {}).get(key) != (other or {}).get(key)]
            faults.append(f"{RECORD}: both sides changed {name}: {', '.join(fields)}")
            continue
        row = there if mine in (was, other) else here
        if row and here and there:
            kept = here if before and there["fingerprint"] == before["fingerprint"] else there
            row = {**row, "fingerprint": kept["fingerprint"]}
        rows += [row] if row else []
    if faults:
        raise Refused("\n".join(faults))
    (root / RECORD).write_text(json.dumps({"theorems": rows}, ensure_ascii=False, indent=2) + "\n")


def join(root, revision):
    if git(root, "status", "--porcelain", "--untracked-files=no"):
        raise Refused("commit your changes first")
    sides = [git(root, "rev-parse", name).strip() for name in ("HEAD", f"{revision}^{{commit}}")]
    base = git(root, "merge-base", *sides).strip()
    if base == sides[1]:
        return f"{revision} is already in this branch"
    faults = [f"{name}: nobody read this: {fault}" for side, name in zip(sides, ("this branch", revision))
              for fault in unread(root, side)]
    if faults := faults or list(same_blocks(root, base, sides)):
        raise Refused("\n".join([*faults, "Read these pages and join by hand"]))
    git(root, "merge", "--no-ff", "--no-commit", sides[1], check=False)
    try:
        conflicts = set(git(root, "diff", "--name-only", "--diff-filter=U", "-z").split("\0")) - {""}
        stale = conflicts & {SOURCES, RECORD} if SOURCES in conflicts else set()
        if other := sorted(conflicts - {LIST, SITE} - stale):
            raise Refused(f"these files conflict: {', '.join(other)}")
        if RECORD in stale:
            write_record(root, base, sides)
        if stale:
            git(root, "checkout", "--theirs", "--", SOURCES)
            git(root, "add", *stale)
        write_list(root, base, sides)
        site = runpy.run_path(str(root / BUILD))
        (root / SITE).write_text(json.dumps(site["digests"](site["render"]()), indent=2) + "\n")
        git(root, "add", LIST, SITE)
        parents = [word for side in sides for word in ("-p", side)]
        planned = git(root, "commit-tree", git(root, "write-tree").strip(), *parents, "-m", "Planned join").strip()
        if faults := list(lost_tests.lost(root, planned)):
            raise Refused("\n".join([*faults, "Join by hand and keep these tests"]))
        git(root, "commit", "--quiet", "-m", f"Merge {revision} and write the page digests again")
    except BaseException:
        git(root, "merge", "--abort", check=False)
        raise
    done = f"joined {revision}: {git(root, 'rev-parse', 'HEAD').strip()}"
    return f"{done}\n{STALE}" if stale else done


def only_lost(root, revision, base):
    """Print each lost test and return the exit status."""
    try:
        merges, faults = lost_tests.lost_since(root, revision, base)
    except lost_tests.Unreadable as error:
        raise SystemExit(f"NOT COMPARED. {error}") from error
    print("".join(f"LOST {fault}\n" for fault in faults), end="")
    print(f"{len(merges)} joins, {len(faults)} tests lost")
    return 1 if faults else 0


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("revision", nargs="?", default="origin/next")
    parser.add_argument("--lost", metavar="REV", help="only name the tests that the joins of REV lost")
    parser.add_argument("--since", metavar="BASE", default="origin/next", help="with --lost, where the joins start")
    arguments = parser.parse_args()
    root = Path(git(Path.cwd(), "rev-parse", "--show-toplevel").strip())
    if arguments.lost:
        return only_lost(root, arguments.lost, arguments.since)
    try:
        print(join(root, arguments.revision))
        return 0
    except (Refused, lost_tests.Unreadable, ValueError) as error:
        raise SystemExit(f"NOT JOINED. {error}") from error


if __name__ == "__main__":
    sys.exit(main())
