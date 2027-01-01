"""Refuse comments and bad patterns that are not on the list of known hits.

  uv run --project scripts/code_rules scripts/check-code-rules.py
  ... --update            take repaired hits off the list
  ... --show RULE [PATH]  print each hit of a rule, below a path
  ... --base BRANCH       also compare the list and the records of runs with the merge base

The guide is docs/development/code-rules.md.
"""

from __future__ import annotations

import argparse
from collections import Counter, defaultdict
from functools import cache
import io
import json
from pathlib import Path
import re
import runpy
import subprocess
import sys
import tarfile
import tempfile

from code_rules.cargo import feature_hits, toolchain_hits
from code_rules.comparisons import comparison_hits
from code_rules.families import family_hits, walk_hits
from code_rules.hits import Hit
from code_rules.internal_modules import LISTED as INTERNAL, internal_hits, widened
from code_rules.lean import all_file_hits
from code_rules.lean_coupling import EXCEPTIONS, added_exceptions, coupling_hits, raised_counts
from code_rules.promises import LIST, new_docs, promises
from code_rules.records import finality_hits, record_hits
from code_rules.refusal_moves import moved_refusals
from code_rules.run_records import merge_base, relabelled_hits, unmarked_hits
from code_rules.source_size import DIVIDED, PROGRAM as SIZES, RULE as OVERSIZED, raised_sizes, size_hits
from code_rules.sources import ToolError, refuse_unread, switched_off_hits
from code_rules.tools import ast_grep, output, project_hits, ruff_hits, shell_hits, syntax_hits

ROOT = Path(__file__).resolve().parents[1]
CHECK = "scripts/check-code-rules.py"
KNOWN = "scripts/code_rules/known-hits.json"
RUST_REFUSALS = "scripts/bare-refusals.json"
SHOWN = 12
APPROVED = {
    ("runtime/examples/hostile_wires/planting.rs", "stand-in"): (
        2,
        "MockProver evaluates the gates, lookups and copies of the unchanged pinned circuit on "
        "chosen cell values. It makes no proof and stands in for nothing.",
    ),
}
COUPLING = {
    "wrong-import": "It runs against the layers in docs/development/code-rules.md. Move the shared part.",
    "stale-import-exception": f"No such import breaks a direction. Take it out of {EXCEPTIONS}.",
    "unplaced-module": "Give it an area in scripts/code_rules/lean_coupling.py, so that the rules hold.",
    "proof-imports-test": "A proof needs no test or script. Move what they share out of tests/.",
    "private-reach": "It opens a private name of another module. Use or state a public interface there.",
}
RULES = {
    "missing-unittest-main": 'Start the tests with unittest.main() under if __name__ == "__main__":',
    "uncalled-shell-test": "Call this shell test from a workflow, script or test.",
    "rule-count": "Match each assertion to its source position. Equal list lengths do not identify rules.",
    "runner-prose": "Decide the test outcome from the failure code. Render the message afterward.",
    "formatted-output": "cargo fmt rewrites this compiler output. Load it with include!.",
    "unchecked-opcode": "Use operandGroup for variable four-bit ledger operands.",
    "partial-call-reset": "Use LedgerState.resetCallEffects to clear all six call effects.",
    "comment": "Say it in a name, a type, a test or a guide. A gap becomes a failing check.",
    "doc-attribute": "Use /// for a listed Rust promise.",
    "private-doc": "Use one adjacent sentence for a Lean def or Rust fn.",
    "function-doc": "Write one sentence of at most 140 characters immediately above the function.",
    "excuse": "Repair the gap, or make it a failing check or an issue.",
    "positioned-name": "Keep source positions out of generated names. Use a fresh binder.",
    "unproved": "The kernel did not check this claim. Prove it.",
    "outside-kernel": "No theorem can say what this code does. Write a total definition.",
    "second-write": "Only the accepted output is written, in one place. Add the file to the output.",
    "silent-default": "A new form gets this answer unseen. Name every form of the match.",
    "proof-budget": "Thousands of heartbeats. Split the proof instead of raising the limit.",
    "suppressed-check": "Repair what the tool reports, or give the reason in the tool's own field.",
    "swallowed-error": "A failure here looks like success. Handle it or let it stop the run.",
    "lost-name": "A repeated name hides a test, and an undefined one stops the program.",
    "shell-warning": "ShellCheck reports a script that can go wrong. Repair it.",
    "panic": "One bad input stops the host application. Return an error.",
    "skipped-test": "A test that does not run looks green. Run it, or fail when its input is gone.",
    "unrun-test-file": "Add the test file to a workflow step, or the line EVERY_PULL_REQUEST = True to the file.",
    "unrun-test": "No job runs this Rust test. A listed reason is no run. Add it to a job, or "
                  "name the program that starts it on a node.",
    "either-outcome": "This test passes when the call fails and when it works. Say which must be.",
    "ledger-name": "This test has no real ledger or node. Say in the name that the chain is fake.",
    "plan-input-codec": "Decode initial and deferred inputs with plan_input_value.",
    "call-without-origin": "Pass the whole proof. A call without its origin is always refused.",
    "stale-impact-plan": "Use Impact schema 2 and supply circuit.sharedBindings.",
    "scale-parser": "Keep base58 out of the runtime. Disable scale-value defaults and use no optional features.",
    "unknown-feature": "No crate has this Cargo feature, so the command fails. Remove it.",
    "unpinned-rust": "Name the Rust version: cargo +1.100.0. The default differs per machine.",
    "crash-as-refusal": "A crash passes this test. Require exit code 1, or use tests/refused.sh. In a catch, name the error and throw the rest.",
    "vague-refusal": "Any error passes this test. Name the expected error.",
    "stand-in": "A simulator or mock is no evidence. Use real keys, proofs and a real ledger.",
    "finality-height": "Pair the finalized head hash with its own height.",
    "comparison-evidence": "Compact's in-process runtime is no evidence. Its result must say so.",
    "unmarked-record": "It does not say which run it was. Its program must write a time or commit.",
    "relabelled-record": "Do not edit the record of a run. Run it again, or withdraw the entry.",
    "unpublished-version": "Midnight did not publish this version. See midnight-releases.json.",
    "family-import": "A family file uses its own family and the shared file. Move the helper there.",
    "syntax-walk": "Read the expression with readTree and match on its form.",
    "internal-reach": "Only its folder and the listed users may use an internal module.",
    "stale-internal-user": "Take the entry out of scripts/code_rules/internal-modules.json.",
    "oversized-file": "An agent cannot load it in one read. Split it: docs/designs/source-file-size.md.",
    **COUPLING,
}
Counts = dict[str, dict[str, int]]


def source_files(root: Path) -> list[str]:
    """Return the tracked files and the new files that Git does not ignore."""
    command = ["git", "ls-files", "-z", "--cached", "--others", "--exclude-standard"]
    names = sorted(set(output(command, root, (0,)).split("\0")) - {""})
    return [name for name in names if (root / name).is_file() and not (root / name).is_symlink()]


def source_hits(root: Path, files: list[str]) -> list[Hit]:
    """Return the hits of every rule that reads the given files."""

    def ending(*suffixes: str) -> list[str]:
        return [name for name in files if name.endswith(suffixes)]

    refuse_unread(root, files)
    found = list(all_file_hits(root, ending(".lean", ".lean.in")))
    found += switched_off_hits(root, files)
    found += size_hits(root, files)
    found += coupling_hits(root, files)
    found += internal_hits(root, files)
    found += family_hits(root, files)
    found += walk_hits(root, files)
    found += syntax_hits(root, files)
    if LIST in files or root == ROOT and (root / "AGENTS.md").exists():
        try:
            promises(root)
        except (OSError, ValueError) as error:
            raise ToolError(str(error)) from error
    found += ruff_hits(root, ending(".py"))
    main = re.compile(r'^if __name__ == "__main__":\n(?: .*\n|\n)*? +unittest\.main\(', re.M)
    for path in ending(".py"):
        if Path(path).name.startswith("test_"):
            text = (root / path).read_text()
            if "(unittest.TestCase)" in text and not main.search(text):
                found.append(Hit("missing-unittest-main", path, 1, "missing test entry point"))
    found += shell_hits(root, ending(".sh"))
    if any(name.startswith("tests/") for name in ending(".sh")):
        check = runpy.run_path(str(Path(__file__).with_name("check-unrun-lean.py")))
        found += [Hit("uncalled-shell-test", path, 1, "no caller") for path in check["unrun_shell"](root, files)]
    found += feature_hits(root, files)
    found += toolchain_hits(root, files)
    found += finality_hits(root, ending(".rs"))
    found += record_hits(root, ending(".json"))
    return [*found, *unmarked_hits(root, files), *comparison_hits(root, files)]


def counted(hits: list[Hit]) -> Counts:
    """Add up the hits per file and rule."""
    counts: Counts = defaultdict(lambda: defaultdict(int))
    for hit in hits:
        counts[hit.path][hit.rule] += hit.count
    return {path: dict(sorted(counts[path].items())) for path in sorted(counts)}


def changes(found: Counts, known: Counts) -> tuple[list[tuple], list[tuple]]:
    """Return the (path, rule, found, known) rows that grew and those that shrank."""
    grown, shrunk = [], []
    for path in sorted(found.keys() | known.keys()):
        now, before = found.get(path, {}), known.get(path, {})
        for rule in sorted(now.keys() | before.keys()):
            row = (path, rule, now.get(rule, 0), before.get(rule, 0))
            if rule == OVERSIZED and 0 < row[2] < row[3]:
                continue
            if row[2] != row[3] or rule not in now:
                (grown if row[2] > row[3] else shrunk).append(row)
    return grown, shrunk


def explained(grown: list[tuple], hits: list[Hit]) -> list[str]:
    """Describe each new hit with its places and what to do."""
    lines = []
    for path, rule, now, before in grown:
        lines.append(f"{path}: {rule} {now}, known {before}. {RULES[rule]}")
        places = [hit for hit in hits if (hit.path, hit.rule) == (path, rule)]
        lines += [f"  {place(hit)}" for hit in places[:SHOWN]]
        if len(places) > SHOWN:
            lines.append(f"  and {len(places) - SHOWN} more")
    return lines


def place(hit: Hit) -> str:
    """Return the position and the first line of a hit."""
    return f"{hit.path}:{hit.line}: {hit.text.strip().splitlines()[0][:100]}"


def written(counts: Counts) -> str:
    """Return the list as JSON with one line per file."""
    rows = [f"{json.dumps(path)}: {json.dumps(rules)}" for path, rules in counts.items()]
    return "{\n" + ",\n".join(rows) + "\n}\n"


def lowered(found: Counts, known: Counts) -> Counts:
    """Return the known list without repaired hits. No count can rise."""
    rows = {
        path: {rule: n if rule == OVERSIZED and count else min(n, count)
               for rule, n in rules.items() for count in [found.get(path, {}).get(rule, 0)]}
        for path, rules in known.items()
    }
    kept = {path: {rule: n for rule, n in rules.items() if n} for path, rules in rows.items()}
    return {path: rules for path, rules in kept.items() if rules}


def related_checks(root: Path) -> list[str]:
    """Run the two older refusal checks, which keep their own tests and list."""
    failed = []
    for name in ("check-refusal-guards.py", "check-bare-refusals.py"):
        command = [sys.executable, "-B", str(root / "scripts" / name)]
        done = subprocess.run(command, capture_output=True, text=True, check=False)
        if done.returncode:
            failed += done.stderr.splitlines() or [f"{name} failed without a message"]
        elif name == "check-bare-refusals.py":
            print(done.stdout, end="")
    return failed


def report(hits: list[Hit], update: bool) -> list[str]:
    """Compare the hits with the list and return what is wrong."""
    found = counted(hits)
    if not (ROOT / KNOWN).is_file():
        if update:
            (ROOT / KNOWN).write_text(written(found))
        return [f"{KNOWN} was missing. Only a joint merge may make a new list, with --update."]
    known = json.loads((ROOT / KNOWN).read_text())
    grown, shrunk = changes(found, known)
    if update:
        (ROOT / KNOWN).write_text(written(lowered(found, known)))
        shrunk = []
    lines = explained(grown, hits)
    lines += [f"{path}: {rule} {now}, known {before}" for path, rule, now, before in shrunk]
    if shrunk:
        lines.append("Repaired hits must leave the list: run this command with --update.")
    return lines


def listed(text: str) -> Counter[str]:
    """Return the total of each rule in a list of known hits."""
    total: Counter[str] = Counter()
    for path, rules in json.loads(text).items():
        total.update(rules)
        if path == "docs/review/core/Challenge.lean.in":
            total["unproved"] -= rules.get("unproved", 0)
    return total


def approved(base_list: str, now_list: str) -> Counter[str]:
    """Return the hits of each rule that APPROVED allows and the merge base does not list yet."""
    before, now = json.loads(base_list), json.loads(now_list)
    total: Counter[str] = Counter()
    for (path, rule), (count, _) in APPROVED.items():
        found = min(count, now.get(path, {}).get(rule, 0))
        total[rule] += max(0, found - before.get(path, {}).get(rule, 0))
    return total


def divided_files(root: Path) -> dict[str, list[str]]:
    """Return the parts of each divided file, by the file that they come from."""
    return json.loads((root / DIVIDED).read_text()) if (root / DIVIDED).is_file() else {}


def rust_private_docs(root, start):
    archive = subprocess.run(
        ["git", "archive", start, "--", "*.rs", LIST, "Noctium"], cwd=root, capture_output=True, check=True
    )
    with tempfile.TemporaryDirectory() as directory:
        base = Path(directory).resolve()
        with tarfile.open(fileobj=io.BytesIO(archive.stdout)) as files:
            files.extractall(base, filter="data")
        allowed = promises(base)
        paths = [str(path.relative_to(base)) for path in base.rglob("*.rs") if path.is_file()]
        return sum(match["ruleId"] == "private-doc-rust"
                   and (match["file"], match["range"]["start"]["line"] + 1) not in allowed
                   for match in ast_grep(base, paths))


def raised(root: Path, base: str) -> list[str]:
    """Describe each rule whose listed total rose. Only a new rule may bring hits."""
    if not (root / KNOWN).is_file():
        return []
    start = merge_base(root, base)
    if not output(["git", "ls-tree", "--name-only", start, "--", KNOWN], root, (0,)):
        print(f"NOT COMPARED: the merge base {start[:9]} has no {KNOWN}. The totals start here.")
        return []
    base_list = output(["git", "show", f"{start}:{KNOWN}"], root, (0,))
    before = listed(base_list)
    old_check = output(["git", "show", f"{start}:{CHECK}"], root, (0,))
    now_list = (root / KNOWN).read_text()
    now = listed(now_list)
    before += approved(base_list, now_list)
    if not (root / LIST).exists():
        problems = []
    else:
        rules = "scripts/code_rules/rules/docs.yml"
        if now["private-doc"] > before["private-doc"] and output(
            ["git", "ls-tree", "--name-only", start, "--", rules], root, (0,)
        ) and "restricted-members:" not in output(["git", "show", f"{start}:{rules}"], root, (0,)):
            previous = sum(row.get("private-doc", 0) for path, row in json.loads(base_list).items()
                           if path.endswith(".rs"))
            before["private-doc"] += rust_private_docs(root, start) - previous
        diff = output(["git", "-c", "core.quotePath=true", "diff", "--no-renames", "--unified=0",
                       "--src-prefix=a/", "--dst-prefix=b/", "--no-color", start, "--",
                       "Noctium/*.lean", "runtime/src/*.rs"], root, (0,))

        @cache
        def source(file, old):
            if old:
                return output(["git", "show", f"{start}:{file}"], root, (0,)).split("\n")
            return (root / file).read_text().split("\n")

        @cache
        def generated(file, old):
            return file.endswith(".rs") and "Generated by Noctium" in source(file, old)[0]

        problems = [f"{file}:{line}: unlisted core documentation"
                    for file, line in new_docs(diff, promises(root), generated, source)]
    if output(["git", "ls-tree", "--name-only", start, "--", RUST_REFUSALS], root, (0,)):
        recorded = json.loads(output(["git", "show", f"{start}:{RUST_REFUSALS}"], root, (0,)))
        current = json.loads((root / RUST_REFUSALS).read_text())

        def read_rust(path, old):
            if not path.endswith(".rs") or not (root / path).resolve().is_relative_to(root):
                return ""
            if old:
                if not output(["git", "ls-tree", "--name-only", start, "--", path], root, (0,)):
                    return ""
                return output(["git", "show", f"{start}:{path}"], root, (0,))
            return (root / path).read_text() if (root / path).is_file() else ""

        before_counts = {path: entry["count"] for path, entry in recorded.items()}
        after_counts = {path: entry["count"] for path, entry in current.items()}
        moved = moved_refusals(before_counts, after_counts, read_rust)
        for path, count in after_counts.items():
            limit = before_counts.get(path, 0)
            if count > limit + moved[path]:
                problems.append(f"{path}: {count} bare Rust refusals, {limit} at the merge base.")
    if output(["git", "ls-tree", "--name-only", start, "--", SIZES], root, (0,)):
        problems += raised_sizes(
            json.loads(base_list), json.loads(now_list), divided_files(root),
            lambda path: int(output(["git", "cat-file", "-s", f"{start}:{path}"], root, (0,))),
            lambda path: (root / path).stat().st_size,
        )
    if output(["git", "ls-tree", "--name-only", start, "--", EXCEPTIONS], root, (0,)):
        allowed = output(["git", "show", f"{start}:{EXCEPTIONS}"], root, (0,))
        problems += added_exceptions(allowed, (root / EXCEPTIONS).read_text())
        problems += raised_counts(json.loads(base_list), json.loads(now_list), divided_files(root))
    if output(["git", "ls-tree", "--name-only", start, "--", INTERNAL], root, (0,)):
        listed_users = json.loads(output(["git", "show", f"{start}:{INTERNAL}"], root, (0,)))
        divided = {
            module
            for module in listed_users
            if output(["git", "ls-tree", start, "--", module.replace(".", "/") + "/"], root, (0,))
        }
        current = json.loads((root / INTERNAL).read_text()) if (root / INTERNAL).is_file() else {}
        problems += widened(listed_users, current, divided)
    template = "docs/review/core/Challenge.lean.in"
    limit = json.loads(base_list).get(template, {}).get("unproved", 24)
    if json.loads(now_list).get(template, {}).get("unproved", 0) > min(24, limit):
        problems.append(f"{template}: added an unproved comparator question")
    return problems + [
        f"{KNOWN}: {rule} {now[rule]}, {before[rule]} at the merge base. The list may only shrink."
        for rule in sorted(now)
        if rule != OVERSIZED and now[rule] > before[rule] and f'"{rule}":' in old_check
    ]


def totals(hits: list[Hit]) -> list[str]:
    """Return the number of hits and files for each rule."""
    lines = []
    for rule in RULES:
        chosen = [hit for hit in hits if hit.rule == rule]
        number, files = sum(hit.count for hit in chosen), len({hit.path for hit in chosen})
        lines.append(f"  {rule}: {number} in {files} files")
    return lines


def main() -> int:
    parser = argparse.ArgumentParser(description=(__doc__ or "").splitlines()[0])
    parser.add_argument("--update", action="store_true", help="take repaired hits off the list")
    parser.add_argument("--show", nargs="+", metavar=("RULE", "PATH"), help="print each hit")
    parser.add_argument("--base", metavar="BRANCH", help="compare the list and the records of runs")
    options = parser.parse_args()
    try:
        hits = [*source_hits(ROOT, source_files(ROOT)), *project_hits(ROOT)]
        hits += relabelled_hits(ROOT, options.base) if options.base else ()
    except ToolError as error:
        sys.stdout.flush()
        print(f"RED: {error}", file=sys.stderr)
        return 2
    if options.show:
        rule, below = options.show[0], options.show[1] if len(options.show) > 1 else ""
        chosen = [hit for hit in hits if hit.rule == rule and hit.path.startswith(below)]
        print("\n".join(map(place, chosen)))
        return 0
    problems = [*report(hits, options.update), *related_checks(ROOT)]
    problems += raised(ROOT, options.base) if options.base else ()
    if problems:
        sys.stdout.flush()
        print("RED: " + "\nRED: ".join(problems), file=sys.stderr)
        return 1
    print("No new hits. Known hits that are left to repair:")
    print("\n".join(totals(hits)))
    if not options.base:
        print("List and run records not compared. Give --base BRANCH before you hand off.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
