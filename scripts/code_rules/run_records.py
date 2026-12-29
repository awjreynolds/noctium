"""Refuse a changed record of a run that shows no sign of a new run."""

from __future__ import annotations

from collections.abc import Iterator
from dataclasses import dataclass, field
import hashlib
import json
from pathlib import Path
from os.path import normpath
import re
import subprocess

from code_rules.hits import Hit
from code_rules.native_rows import RECIPES, RECORDS, TABLE, WITHDRAWALS, native_row_hits
from code_rules.replay_withdrawals import TABLE as REPLAY_TABLE, mask_approved_replay_withdrawals, open_replays, reviewed_replays
from code_rules.records import words
from code_rules.tools import output
from code_rules.withdrawn_rows import history_problems, host_split
from code_rules.withdrawn_rows import load as load_withdrawals

INITIALIZER_RECORD = "docs/development/sdk-initializer-deployment.json"
PLACE = re.compile(r"^(?:docs|sdk|tests)/(?!.*fixtures?/)", re.IGNORECASE)
RECORD = re.compile(
    r"^docs/development/(?!.*(?:policy|candidate|gate-records))|^docs/compatibility/native-(?!.*recipes)"
    r"|^(?!docs/).*(?:evidence|receipt|readback|replay|comparison-|observation)"
)
DATE = re.compile(r"^20\d\d-\d\d-\d\d(?:[T ]|$)")
RUN_KEY = re.compile(
    r"(?:seconds|millis\w*|elapsed|duration)$|^(?:run|job|attempt)Ids?$"
    r"|(?:transaction|tx|extrinsic|intent)(?:Ids?|Hash(?:es)?)$"
    r"|(?:block|finalized|inclusion)(?:Block)?Hash$|height$|contractAddress$|^nonce$",
    re.IGNORECASE,
)
COMMIT = re.compile(r"^[0-9a-f]{40}$")
COMMIT_KEY = re.compile(r"(?:commit|revision)$", re.IGNORECASE)
OTHER_COMMIT = re.compile(
    r"(?:ledger|zkir|lean|tool|zeppelin|original|historical|compact)\w*$|\bnative\w*\.\w+$",
    re.IGNORECASE,
)
VERSION_KEY = re.compile(r"version|major|minor|patch|schema|format|edition", re.IGNORECASE)
SIZE_KEY = re.compile(r"^(?:bytes|size|length|lines)$", re.IGNORECASE)
DIGEST = re.compile(r"^(?:0x)?[0-9a-f]{64}$")
COMMAND_KEY = re.compile(r"command|launcher|script|(?:^|replay)run$", re.IGNORECASE)
LABELS = (
    (re.compile(r"\b(?:0x)?[0-9a-f]{40,}\b"), "H"),
    (re.compile(r"midnight-ledger-[\w.-]+|\b(?:zkir|ledger)[ -]?v?\d+(?:\.\d+)*", re.I), "V"),
    (re.compile(r"\b\d+(?:\.\d+)+(?:-rc\.\d+)?\b"), "V"),
)
PROOF_SCRIPT = re.compile(r"^scripts/proofs/.*\.py$")
WITHDRAWN = "needs evidence"
MISSING = object()


@dataclass(frozen=True)
class Edit:
    """A changed value that no program had to measure."""

    path: str
    label: bool
    gone: bool = False


@dataclass
class Change:
    """What differs below one JSON value: marks of a run, and the rest."""

    marked: bool = False
    ran: bool = False
    renewed: bool = False
    pending: list[Edit] = field(default_factory=list)
    lost: list[Edit] = field(default_factory=list)
    refused: list[Edit] = field(default_factory=list)

    def add(self, below: Change) -> None:
        """Take over what a child value found."""
        self.marked |= below.marked
        self.ran |= below.ran
        self.renewed |= below.renewed
        self.pending += below.pending
        self.lost += below.lost
        self.refused += below.refused

    def settle(self) -> Change:
        """Judge the changes in the smallest object that also has marks of a run."""
        if self.marked:
            self.refused += [
                edit for edit in self.pending if not (self.renewed if edit.gone else self.ran)
            ]
            self.pending = []
        return self

    def judge_lost(self, siblings: list[Change]) -> None:
        """Judge the removed list items by the marks beside their list."""
        if any(beside.marked for beside in siblings):
            if not any(beside.renewed for beside in siblings):
                self.refused += self.lost
            self.lost = []


def is_mark(key: str, path: str, value: object, siblings: dict | None = None) -> bool:
    """Tell whether a value names the time, commit, transaction or length of a run."""
    if key == "nonce" and siblings is not None and "color" in siblings and "value" in siblings:
        return False
    if isinstance(value, bool) or value is None or value is MISSING:
        return False
    if isinstance(value, str) and DATE.match(value):
        return True
    if isinstance(value, str) and COMMIT.match(value) and COMMIT_KEY.search(key):
        return not OTHER_COMMIT.search(path)
    return bool(RUN_KEY.search(key)) and not isinstance(value, dict | list)


def is_result(key: str, old: object, new: object, siblings: dict) -> bool:
    """Tell whether a changed number is a measured result and no version or file size."""
    numbers = all(isinstance(value, int | float) for value in (old, new))
    if not numbers or isinstance(old, bool) or isinstance(new, bool) or VERSION_KEY.search(key):
        return False
    pinned = any(isinstance(value, str) and DIGEST.match(value) for value in siblings.values())
    return not (SIZE_KEY.match(key) and pinned)


def is_label(key: str, old: object, new: object) -> bool:
    """Tell whether only a name, a version, a digest or a command differs."""

    def plain(value: object) -> str:
        text = "" if value is MISSING else json.dumps(value)
        for pattern, name in LABELS:
            text = pattern.sub(name, text)
        return text

    if COMMAND_KEY.search(key) or VERSION_KEY.search(key):
        return True
    return plain(new) in (plain(old), '"H"', '"V"')


def pairs(old: list, new: list) -> Iterator[tuple[object, object]]:
    """Pair the list items that are not the same on both sides, and yield the same ones once.

    An item without a partner is paired with MISSING.
    """
    left = list(old)
    changed = []
    for item in new:
        if item in left:
            left.remove(item)
            yield item, item
        else:
            changed.append(item)
    def name(item):
        return item.get("name") if isinstance(item, dict) else None

    for item in changed:
        match = next((i for i, previous in enumerate(left) if name(previous) == name(item)), None)
        yield (left.pop(match) if match is not None else MISSING), item
    for item in left:
        yield item, MISSING


def compare(old: object, new: object, key: str, path: str, siblings: dict) -> Change:
    """Collect the changes below one value.

    A new mark in one list item shows a new run of that item. It does not explain where another item
    went, so a removed item also needs a new mark outside its list.
    """
    found = Change()
    if new is MISSING:
        found.pending.append(Edit(f"{path} is gone", label=False, gone=True))
        return found
    if isinstance(new, dict):
        before = old if isinstance(old, dict) else {}
        gone = [name for name in before if name not in new]
        children = []
        marks = []
        for name in [*new, *gone]:
            below = f"{path}.{name}" if path else name
            values = before.get(name, MISSING), new.get(name, MISSING)
            child = compare(*values, name, below, new)
            if name in gone and isinstance(before[name], dict):
                found.lost += child.pending
            else:
                children.append(child)
                if not isinstance(values[1], dict | list):
                    marks.append(child)
        if found.lost:
            found.judge_lost(marks)
        for child in children:
            if child.lost:
                child.judge_lost([other for other in children if other is not child])
            found.add(child)
        return Change() if new.get("status") == WITHDRAWN else found.settle()
    if isinstance(new, list):
        for before, value in pairs(old if isinstance(old, list) else [], new):
            item = compare(before, value, key, f"{path}[]", siblings)
            if value is MISSING:
                item.lost, item.pending = item.pending, []
            found.add(item)
        if found.marked and not found.renewed:
            found.refused += found.lost
            found.lost = []
        return found.settle()
    found.marked = is_mark(key, path, new, siblings)
    if old != new or type(old) is not type(new):
        found.renewed = found.marked
        found.ran = found.marked or is_result(key, old, new, siblings)
        if not found.ran:
            found.pending.append(Edit(path, is_label(key, old, new)))
    return found


def relabelled(old: object, new: object) -> list[str]:
    """Return the changed places of a record that no mark of a new run explains.

    A record without any mark is refused only when nothing but labels changed.
    """
    found = compare(old, new, "", "", {})
    found.refused += found.lost
    if not found.ran and not found.lost and all(edit.label for edit in found.pending):
        found.refused += found.pending
    else:
        found.refused += [edit for edit in found.pending if edit.gone]
    return [edit.path for edit in found.refused]


def has_mark(value: object, key: str = "", path: str = "", siblings: dict | None = None) -> bool:
    """Tell whether a record holds any mark of its run."""
    if isinstance(value, dict):
        return any(has_mark(child, name, f"{path}.{name}", value) for name, child in value.items())
    if isinstance(value, list):
        return any(has_mark(child, key, path) for child in value)
    return is_mark(key, path, value, siblings)


def is_record(path: str) -> bool:
    """Tell whether a JSON file records a run."""
    return path.endswith(".json") and bool(PLACE.search(path) and RECORD.search(path))


def names_axioms(value: object) -> bool:
    """Tell whether a record lists the axioms of Lean declarations."""
    if isinstance(value, dict):
        return isinstance(value.get("axioms"), list) or any(map(names_axioms, value.values()))
    return isinstance(value, list) and any(map(names_axioms, value))


def is_repeated_proof(raw: bytes, scripts: str) -> bool:
    """Tell whether a proof script pins this exact Lean report, so that a run repeats it."""
    return hashlib.sha256(raw).hexdigest() in scripts and names_axioms(json.loads(raw))


def is_bundle_manifest(value: object) -> bool:
    """Recognize a compiler inventory with no run results."""
    if not isinstance(value, dict) or value.keys() - {
        "compiler", "entries", "kind", "ledgerRevision", "profile", "schemaVersion",
        "stages", "zkirRevision",
    }:
        return False
    compiler = value.get("compiler")
    entries = value.get("entries")
    stages = value.get("stages", [])
    return (
        isinstance(compiler, dict)
        and not compiler.keys() - {"sourceDigest", "implementation", "toolchain"}
        and isinstance(compiler.get("sourceDigest"), str)
        and re.fullmatch(r"[0-9a-f]{64}", compiler["sourceDigest"]) is not None
        and all(isinstance(v, str) for v in compiler.values())
        and isinstance(stages, list) and all(isinstance(stage, str) for stage in stages)
        and all(isinstance(v, (str, int)) for k, v in value.items()
                if k not in ("compiler", "entries", "stages"))
        and isinstance(entries, list) and bool(entries)
        and all(
            isinstance(entry, dict)
            and entry.keys() == {"name", "path", "role", "sha256", "size"}
            and all(isinstance(entry[k], str) and entry[k] for k in ("name", "path", "role"))
            and isinstance(entry["sha256"], str)
            and re.fullmatch(r"[0-9a-f]{64}", entry["sha256"]) is not None
            and type(entry["size"]) is int and entry["size"] >= 0
            for entry in entries
        )
    )


def unmarked_hits(root: Path, files: list[str]) -> Iterator[Hit]:
    """Report each record that names no run, unless a proof script makes it again."""
    scripts = "\n".join((root / path).read_text() for path in files if PROOF_SCRIPT.match(path))
    for path in filter(is_record, files):
        raw = (root / path).read_bytes()
        value = json.loads(raw)
        if not has_mark(value) and not is_bundle_manifest(value) and not is_repeated_proof(raw, scripts):
            yield Hit("unmarked-record", path, 1, "no time, commit, run or transaction")


def changed_files(root: Path, base: str) -> Iterator[tuple[str, str | None]]:
    """Yield JSON changes, with no destination for a deletion."""
    command = ["git", "diff", "--find-renames", "--find-copies-harder", "-l0", "--name-status"]
    fields = iter(output([*command, "-z", base, "--", "*.json"], root, (0,)).split("\0")[:-1])
    for status in fields:
        old = next(fields)
        if status[0] in "RC":
            yield old, next(fields)
        elif status[0] == "D":
            yield old, None
        elif status[0] == "M":
            yield old, old


def missing_record_hits(root: Path, record: str) -> Iterator[Hit]:
    name = Path(record).name
    command = ["git", "grep", "--untracked", "-Ilz", "-F", "-e", name, "--",
               "*.md", "*.html", "docs/*.json", "scripts/evidence-graph.json",
               "tests/", "*/test/*", "*/tests/*", "*test*.py", "*.test.*", "scripts/check-*"]
    matches = subprocess.run(command, cwd=root, capture_output=True, text=True, check=False)
    if matches.returncode != 1:
        matches.check_returncode()
    reference = re.compile(r"(?<![\w./-])/?(?:[\w.-]+/)*" + re.escape(name) + r"(?![\w./-])")
    for source in matches.stdout.split("\0")[:-1]:
        path = root / source
        text = path.read_text()
        parent = Path(source).parent
        test = path.suffix not in {".md", ".html", ".json"}

        def names(value):
            return any(token in (record, "/" + record) or normpath(parent / token) == record
                       or (test and token == name)
                       for word in words(value) for token in reference.findall(word))

        if source.endswith(".json"):
            data = json.loads(text)
            if source == "scripts/evidence-graph.json":
                for step, details in data.items():
                    if names(details):
                        yield Hit("relabelled-record", record, 1, f"still named by {source} {step}")
                continue
            rows = data.get("rows") if isinstance(data, dict) else None
            if isinstance(rows, list) and all(isinstance(row, dict) and "id" in row for row in rows):
                for row in rows:
                    if names(row):
                        yield Hit("relabelled-record", record, 1, f"still named by {source} {row['id']}")
                if not names({k: v for k, v in data.items() if k != "rows"}):
                    continue
        for line, content in enumerate(text.splitlines(), 1):
            if names(content):
                yield Hit("relabelled-record", record, 1, f"still named by {source}:{line}")
                break


def merge_base(root: Path, base: str) -> str:
    """Return the commit where this branch left the given one."""
    return output(["git", "merge-base", base, "HEAD"], root, (0,)).strip()


def relabelled_hits(root: Path, base: str) -> Iterator[Hit]:
    """Report each place that changed in a record since the merge base without a new run."""
    start = merge_base(root, base)
    table = root / "scripts/code_rules/reviewed-records.json"
    reviewed = json.loads(table.read_bytes()) if table.exists() else {}
    approved = set()
    eligible = {"docs/development/sdk-supplement.json",
                "docs/development/confidential-token-mint-case.json",
                INITIALIZER_RECORD}
    for path in sorted(eligible.intersection(reviewed)):
        review = reviewed[path]
        blob = subprocess.run(["git", "show", f"{start}:{path}"], cwd=root, capture_output=True)
        if blob.returncode:
            continue
        previous = hashlib.sha256(blob.stdout).hexdigest()
        if previous == review["new"]:
            print(f"{path}: reviewed change no longer needed")
        elif previous == review["base"] and (root / path).is_file():
            if hashlib.sha256((root / path).read_bytes()).hexdigest() == review["new"]:
                approved.add(path)
    changed = list(changed_files(root, start))
    removed = {old for old, new in changed if old != new and not (root / old).is_file()}
    for record in sorted(filter(is_record, removed)):
        yield from missing_record_hits(root, record)
    if any(old == WITHDRAWALS for old, _ in changed):
        previous = json.loads(output(["git", "show", f"{start}:{WITHDRAWALS}"], root, (0,)))
        current = load_withdrawals(root, start) if (root / WITHDRAWALS).is_file() else {"rows": {}}
        for reason in history_problems(previous, current):
            yield Hit("relabelled-record", WITHDRAWALS, 1, reason)
    corrections = {}
    if missing := removed & {TABLE, RECIPES, *RECORDS}:
        for path in sorted(missing):
            yield Hit("relabelled-record", path, 1, "required by the native row check")
    elif any(new in {TABLE, RECIPES, WITHDRAWALS, *RECORDS} for _, new in changed):
        yield from native_row_hits(root, start, corrections)
    for old, new in changed:
        if new is None:
            continue
        if old == new == REPLAY_TABLE and TABLE not in removed and (root / WITHDRAWALS).is_file():
            before = json.loads(output(["git", "show", f"{start}:{old}"], root, (0,)))
            after = json.loads((root / new).read_text())
            manifest = load_withdrawals(root, start)
            table_rows = json.loads((root / TABLE).read_bytes())["rows"]
            rows, findings = mask_approved_replay_withdrawals(
                start, before["rows"], after["rows"], manifest,
                reviewed_replays(table_rows, after.get("revision"), before.get("revision")),
                open_replays(table_rows, after, before.get("revision")))
            yield from findings
            normalized = {**after, "rows": rows}
            for place in relabelled(before, normalized):
                yield Hit("relabelled-record", new, 1, place)
            continue
        if new == INITIALIZER_RECORD and not (old == new and new in approved):
            yield Hit("relabelled-record", new, 1, "initializer change needs exact record review")
            continue
        if is_record(new) and not (old == new and new in approved):
            before = json.loads(output(["git", "show", f"{start}:{old}"], root, (0,)))
            after = json.loads((root / new).read_text())
            if old == new and new in corrections:
                for key in corrections[new]:
                    after["observations"][key] = before["observations"][key]
            if old == new == TABLE:
                prior = {row["id"]: row for row in before["rows"]}
                for index, row in enumerate(after["rows"]):
                    previous = prior.get(row["id"])
                    if previous and host_split(start, previous, row):
                        after["rows"][index] = previous
            for place in relabelled(before, after):
                yield Hit("relabelled-record", new, 1, place)
