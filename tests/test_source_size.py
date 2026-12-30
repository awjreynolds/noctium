"""Check that no source file grows past the size that an agent can load in one read.

uv run --project scripts/code_rules python -B tests/test_source_size.py
"""

from __future__ import annotations

import importlib
import json
import shutil
from pathlib import Path
import runpy
import subprocess
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
CHECK = runpy.run_path(str(ROOT / "scripts/check-code-rules.py"))
CHECK_SOURCES = importlib.import_module("code_rules.sources")
RULE = "oversized-file"
LIMIT = 50_000


def git(root: Path, *words: str) -> None:
    """Run Git with an identity that belongs to nobody."""
    identity = ["-c", "user.name=a", "-c", "user.email=a@example.invalid"]
    subprocess.run(["git", *identity, *words], cwd=root, check=True, capture_output=True)


class SourceSize(unittest.TestCase):
    """A new oversized file, a grown one and a stale entry are each refused."""

    def setUp(self):
        directory = tempfile.TemporaryDirectory()
        self.addCleanup(directory.cleanup)
        self.root = Path(directory.name)
        self.known = self.root / CHECK["KNOWN"]
        self.known.parent.mkdir(parents=True)
        shared = CHECK["report"].__globals__
        self.addCleanup(shared.__setitem__, "ROOT", ROOT)
        shared["ROOT"] = self.root

    def write(self, name: str, size: int, first: str = "") -> None:
        path = self.root / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(first + "\n" * (size - len(first.encode())))

    def report(self, known: dict[str, int], *names: str, update: bool = False) -> list[str]:
        self.known.write_text(json.dumps({path: {RULE: size} for path, size in known.items()}))
        return CHECK["report"](CHECK["source_hits"](self.root, sorted(names)), update)

    def sizes(self, *names: str) -> dict[str, int]:
        counts = CHECK["counted"](CHECK["source_hits"](self.root, sorted(names)))
        return {path: rules[RULE] for path, rules in counts.items() if RULE in rules}

    def test_a_new_oversized_file_fails_in_each_language(self):
        for name in ("a.lean", "a.rs", "a.py", "a.ts", "a.mjs", "a.sh"):
            with self.subTest(name):
                self.write(name, LIMIT + 1, "#!/bin/sh\n" if name == "a.sh" else "")
                lines = self.report({}, name)
                self.assertEqual(len(lines), 2, lines)
                self.assertIn(f"{name}: {RULE} 50001, known 0. ", lines[0])
                self.assertEqual(lines[1], f"  {name}:1: 50,001 bytes, the limit is 50,000")

    def test_a_file_at_the_limit_passes(self):
        self.write("a.lean", LIMIT)
        self.assertEqual(self.report({}, "a.lean"), [])

    def test_the_size_is_in_bytes_and_long_lines_do_not_hide_it(self):
        self.write("a.py", LIMIT + 1, "a = '" + "é" * (LIMIT // 2 - 3) + "'\n")
        self.assertIn(f"a.py: {RULE} 50001, known 0. ", self.report({}, "a.py")[0])

    def test_a_listed_file_passes_at_its_size_and_fails_when_it_grows(self):
        self.write("a.rs", LIMIT + 9)
        self.assertEqual(self.report({"a.rs": LIMIT + 9}, "a.rs"), [])
        self.write("a.rs", LIMIT + 10)
        for update in (False, True):
            lines = self.report({"a.rs": LIMIT + 9}, "a.rs", update=update)
            self.assertIn(f"a.rs: {RULE} 50010, known 50009. ", lines[0])
            self.assertEqual(json.loads(self.known.read_text()), {"a.rs": {RULE: LIMIT + 9}})

    def test_a_smaller_file_keeps_its_entry(self):
        self.write("a.rs", LIMIT + 5)
        for update in (False, True):
            self.assertEqual(self.report({"a.rs": LIMIT + 9}, "a.rs", update=update), [])
            self.assertEqual(json.loads(self.known.read_text()), {"a.rs": {RULE: LIMIT + 9}})

    def test_a_file_under_the_limit_or_gone_must_leave_the_list(self):
        self.write("a.rs", LIMIT)
        known = {"a.rs": LIMIT + 9, "gone.rs": LIMIT + 9}
        self.assertEqual(
            self.report(known, "a.rs")[:2],
            [f"a.rs: {RULE} 0, known 50009", f"gone.rs: {RULE} 0, known 50009"],
        )
        self.assertEqual(self.report(known, "a.rs", update=True), [])
        self.assertEqual(json.loads(self.known.read_text()), {})

    def test_compiler_output_and_data_have_no_limit(self):
        self.write("a.rs", LIMIT + 1, CHECK_SOURCES.GENERATED_HEADERS[".rs"] + "\n")
        self.write("a.json", LIMIT + 1, "{}")
        counts = CHECK["counted"](CHECK["source_hits"](self.root, ["a.json", "a.rs"]))
        self.assertNotIn(RULE, counts.get("a.rs", {}))
        self.assertNotIn(RULE, counts.get("a.json", {}))

    def test_only_the_whole_header_of_the_compiler_marks_its_output(self):
        for suffix, writer in ((".rs", "RustBinding"), (".ts", "TypeScriptBinding")):
            header = CHECK_SOURCES.GENERATED_HEADERS[suffix]
            self.assertIn(f'"{header}"', (ROOT / f"Noctium/{writer}.lean").read_text())
            self.write(f"real{suffix}", LIMIT + 1, header + "\n")
            self.assertEqual(self.sizes(f"real{suffix}"), {})
            for first in (
                'export const marker = "Generated by Noctium";\n',
                f"{header} Then changed by hand.\n",
                "// Generated by Noctium.\n",
                f"\n{header}\n",
            ):
                with self.subTest(suffix=suffix, first=first):
                    self.write(f"hand{suffix}", LIMIT + 1, first)
                    self.assertEqual(self.sizes(f"hand{suffix}"), {f"hand{suffix}": LIMIT + 1})

    def test_an_entry_of_zero_is_stale(self):
        self.write("a.rs", 400)
        self.assertEqual(
            self.report({"a.rs": 0, "gone.rs": 0}, "a.rs")[:2],
            [f"a.rs: {RULE} 0, known 0", f"gone.rs: {RULE} 0, known 0"],
        )
        self.assertEqual(self.report({"a.rs": 0, "gone.rs": 0}, "a.rs", update=True), [])
        self.assertEqual(json.loads(self.known.read_text()), {})


class MergeBase(unittest.TestCase):
    """The real check at the merge base refuses every way to list more than before."""

    def setUp(self):
        directory = tempfile.TemporaryDirectory()
        self.addCleanup(directory.cleanup)
        self.root = Path(directory.name)
        self.divided = self.root / "scripts/code_rules/divided-files.json"
        for name in (CHECK["CHECK"], "scripts/code_rules/source_size.py"):
            (self.root / name).parent.mkdir(parents=True, exist_ok=True)
            shutil.copy(ROOT / name, self.root / name)
        self.list({"a.rs": 90_000, "b.rs": 80_000})
        self.commit()

    def commit(self) -> None:
        git(self.root, "init", "-b", "main")
        git(self.root, "add", ".")
        git(self.root, "commit", "-m", "a")

    def list(self, known: dict[str, int]) -> None:
        rows = {path: {RULE: size} for path, size in known.items()}
        (self.root / CHECK["KNOWN"]).write_text(json.dumps(rows))
        for path, size in known.items():
            (self.root / path).parent.mkdir(parents=True, exist_ok=True)
            (self.root / path).write_text("\n" * size)

    def test_the_real_size_counts_and_not_the_number_in_the_list(self):
        self.list({"a.rs": 90_000, "b.rs": 80_000})
        (self.root / "a.rs").write_text("\n" * 70_000)
        git(self.root, "add", ".")
        git(self.root, "commit", "-m", "smaller")
        self.assertEqual("\n".join(CHECK["raised"](self.root, "main")), "")
        (self.root / "a.rs").write_text("\n" * 70_001)
        self.assertEqual("\n".join(CHECK["raised"](self.root, "main")),
                         "a.rs: 70,001 bytes, 70,000 at the merge base.")

    def test_two_branches_that_shrink_one_file_merge_and_pass_together(self):
        lines = [f"line {number:05}\n" for number in range(9_000)]
        (self.root / "a.rs").write_text("".join(lines))
        git(self.root, "add", ".")
        git(self.root, "commit", "-m", "lines")
        for branch, gone in (("one", 10), ("two", 8_000)):
            git(self.root, "checkout", "-q", "-b", branch, "main")
            (self.root / "a.rs").write_text("".join(lines[:gone] + lines[gone + 1 :]))
            self.assertEqual(CHECK["raised"](self.root, "main"), [])
            git(self.root, "commit", "-qam", branch)
        git(self.root, "merge", "-q", "-m", "both", "one")
        self.assertEqual(CHECK["raised"](self.root, "main"), [])

    def raised(self, known: dict[str, int], divided: dict[str, list[str]] | None = None) -> str:
        self.list(known)
        self.divided.unlink(missing_ok=True)
        if divided is not None:
            self.divided.write_text(json.dumps(divided))
        return "\n".join(CHECK["raised"](self.root, "main"))

    def test_only_the_comparator_questions_have_a_separate_limit(self):
        template = "docs/review/core/Challenge.lean.in"
        for file, count, extra, accepted in (
            (template, 24, 0, True),
            (template, 25, 0, False),
            (template, 24, 1, False),
            (template, 23, 1, False),
            ("docs/review/core/Solution.lean.in", 24, 0, False),
        ):
            with self.subTest(file=file, count=count, extra=extra):
                rows = {file: {"unproved": count}, "other.lean": {"unproved": extra}}
                (self.root / CHECK["KNOWN"]).write_text(json.dumps(rows))
                self.assertEqual(not CHECK["raised"](self.root, "main"), accepted)

    def test_an_unchanged_or_smaller_list_passes(self):
        for known in ({"a.rs": 90_000, "b.rs": 80_000}, {"a.rs": 60_000}, {}):
            with self.subTest(known):
                self.assertEqual(self.raised(known), "")

    def test_a_new_file_is_refused_also_when_others_shrink(self):
        for known in (
            {"a.rs": 90_000, "b.rs": 80_000, "c.rs": 60_000},
            {"a.rs": 90_000, "c.rs": 60_000},
            {"c.rs": 90_000, "b.rs": 80_000},
        ):
            with self.subTest(known):
                self.assertIn("c.rs: a new file over 50,000 bytes", self.raised(known))

    def test_the_number_of_an_entry_may_not_rise(self):
        self.list({"a.rs": 90_000, "b.rs": 80_000})
        rows = {"a.rs": {RULE: 90_001}, "b.rs": {RULE: 80_000}}
        (self.root / CHECK["KNOWN"]).write_text(json.dumps(rows))
        self.assertEqual(CHECK["raised"](self.root, "main"),
                         ["a.rs: the list says 90,001 bytes, 90,000 at the merge base."])

    def test_one_file_may_not_grow_while_another_shrinks(self):
        self.assertEqual(
            self.raised({"a.rs": 60_000, "b.rs": 80_001}),
            "b.rs: the list says 80,001 bytes, 80,000 at the merge base.\n"
            "b.rs: 80,001 bytes, 80,000 at the merge base.",
        )

    def test_named_parts_must_be_smaller_than_the_file_was(self):
        divided = {"a.rs": ["a/one.rs", "a/two.rs"]}
        rest = {"b.rs": 80_000}
        self.assertEqual(self.raised({"a/one.rs": 81_000, **rest}, divided), "")
        self.assertEqual(self.raised({"a.rs": 8_999, "a/one.rs": 81_000, **rest}, divided), "")
        for known in (
            {"a/one.rs": 90_000, **rest},
            {"a.rs": 9_000, "a/one.rs": 81_000, **rest},
            {"a/one.rs": 51_000, "a/two.rs": 51_000},
        ):
            with self.subTest(known):
                self.assertIn("A division must make the total smaller", self.raised(known, divided))

    def test_a_part_needs_one_listed_source(self):
        unlisted = self.raised({"c.rs": 60_000}, {"gone.rs": ["c.rs"]})
        self.assertIn("gone.rs: scripts/code_rules/divided-files.json names it, but", unlisted)
        self.assertIn("c.rs: a new file over 50,000 bytes", unlisted)
        twice = self.raised({"c.rs": 60_000}, {"a.rs": ["c.rs"], "b.rs": ["c.rs"]})
        self.assertIn("c.rs: scripts/code_rules/divided-files.json names it as a part of two", twice)

    def test_the_first_list_may_name_the_files_that_exist(self):
        git(self.root, "rm", "-q", "scripts/code_rules/source_size.py")
        (self.root / CHECK["CHECK"]).write_text("RULES = {}\n")
        self.list({})
        git(self.root, "add", ".")
        git(self.root, "commit", "-m", "b")
        self.assertEqual(self.raised({"a.rs": 90_000}), "")


class ApprovedHits(unittest.TestCase):
    """An approved hit allows one file, one rule and one count until the merge base lists it."""

    FILE, RULE = "runtime/examples/hostile_wires/planting.rs", "stand-in"

    def test_only_the_constraint_check_is_approved(self):
        counts = {key: count for key, (count, _) in CHECK["APPROVED"].items()}
        self.assertEqual(counts, {(self.FILE, self.RULE): 2})

    def test_the_allowance(self):
        for title, before, now, count in [
            ("the new entry", {}, {self.FILE: {self.RULE: 2}}, 2),
            ("no more than its count", {}, {self.FILE: {self.RULE: 5}}, 2),
            ("one of the two", {}, {self.FILE: {self.RULE: 1}}, 1),
            ("another file", {}, {"runtime/examples/other.rs": {self.RULE: 2}}, 0),
            ("another rule", {}, {self.FILE: {"panic": 2}}, 0),
            ("in the merge base", {self.FILE: {self.RULE: 2}}, {self.FILE: {self.RULE: 2}}, 0),
        ]:
            with self.subTest(title):
                allowed = CHECK["approved"](json.dumps(before), json.dumps(now))
                self.assertEqual(allowed[self.RULE], count)


if __name__ == "__main__":
    unittest.main()
