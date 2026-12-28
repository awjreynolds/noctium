import contextlib
import io
import json
import runpy
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

from code_rules import long_functions as LONG_FUNCTIONS
from code_rules import sources as SOURCES
from code_rules import tools as TOOLS

ROOT = Path(__file__).resolve().parents[1]
CHECK = runpy.run_path(str(ROOT / "scripts/check-code-rules.py"))
SWITCH_OFF = "ast-grep" + "-ignore"


def long_function_source(name: str, lines: int) -> str:
    return f"fn {name}() {{\n" + "    let _ = 0;\n" * (lines - 2) + "}\n"


class KnownHits(unittest.TestCase):
    """The list of known hits can only get shorter."""

    def setUp(self):
        directory = tempfile.TemporaryDirectory()
        self.addCleanup(directory.cleanup)
        self.root = Path(directory.name)
        self.known = self.root / CHECK["KNOWN"]
        self.known.parent.mkdir(parents=True)
        self.report = CHECK["report"]
        self.addCleanup(self.report.__globals__.__setitem__, "ROOT", ROOT)
        self.report.__globals__["ROOT"] = self.root

    def compare(self, hits: list, known: dict, update: bool = False) -> list[str]:
        self.known.write_text(json.dumps(known))
        return self.report(hits, update)

    def hits(self, count: int) -> list:
        return [TOOLS.Hit("comment", "a.py", line + 1, "# why") for line in range(count)]

    def test_the_known_number_passes(self):
        self.assertEqual(self.compare(self.hits(2), {"a.py": {"comment": 2}}), [])

    def test_generic_counts_do_not_allow_new_long_functions(self):
        hit = TOOLS.Hit("long-function", "runtime/src/lib.rs", 5, "unlisted function")
        self.assertTrue(self.compare([hit], {hit.path: {hit.rule: 1}}))

    def test_a_new_hit_is_shown_with_its_place(self):
        lines = self.compare(self.hits(3), {"a.py": {"comment": 2}})
        self.assertIn("a.py: comment 3, known 2.", lines[0])
        self.assertEqual(lines[-1], "  a.py:3: # why")

    def test_a_repaired_hit_must_leave_the_list(self):
        lines = self.compare(self.hits(1), {"a.py": {"comment": 2}})
        self.assertEqual(lines[0], "a.py: comment 1, known 2")

    def test_update_lowers_a_count_and_drops_a_clean_file(self):
        known = {"a.py": {"comment": 2, "excuse": 1}, "gone.py": {"comment": 1}}
        self.assertEqual(self.compare(self.hits(1), known, True), [])
        self.assertEqual(json.loads(self.known.read_text()), {"a.py": {"comment": 1}})

    def test_update_never_raises_a_count_or_adds_a_file(self):
        known = {"a.py": {"comment": 1}}
        new = TOOLS.Hit("comment", "b.py", 1, "# why")
        self.assertEqual(len(self.compare([*self.hits(2), new], known, True)), 5)
        self.assertEqual(json.loads(self.known.read_text()), known)

    def test_a_missing_list_fails_and_only_update_writes_it(self):
        for update in (False, True):
            self.assertIn("was missing", self.report(self.hits(1), update)[0])
            self.assertEqual(self.known.is_file(), update)
        self.assertEqual(json.loads(self.known.read_text()), {"a.py": {"comment": 1}})

    def test_a_switched_off_file_keeps_failing_after_an_update(self):
        text = f"// {SWITCH_OFF}\n\npub fn a() {{ b().unwrap(); }}\n"
        name = "runtime/src/a.rs"
        (self.root / name).parent.mkdir(parents=True)
        (self.root / name).write_text(text)
        for update in (True, False):
            hits = CHECK["source_hits"](self.root, [name])
            lines = self.compare(hits, {name: {"panic": 1}}, update)
            self.assertIn(f"{name}: suppressed-check 1, known 0.", lines[0])

    def test_the_list_may_not_grow_since_the_merge_base(self):
        def git(*words: str) -> None:
            identity = ["-c", "user.name=a", "-c", "user.email=a@example.invalid"]
            command = ["git", *identity, *words]
            subprocess.run(command, cwd=self.root, check=True, capture_output=True)

        def raised(known: dict) -> list[str]:
            self.known.write_text(json.dumps(known))
            with contextlib.redirect_stdout(io.StringIO()) as shown:
                found = CHECK["raised"](self.root, "main")
            self.assertEqual("NOT COMPARED: the merge base" in shown.getvalue(), first)
            return found

        check = self.root / CHECK["CHECK"]
        check.write_text('RULES = {\n    "comment": "a",\n    "excuse": "b",\n}\n')
        git("init", "-b", "main")
        git("add", ".")
        git("commit", "-m", "a")
        first = True
        self.assertEqual(raised({"a.py": {"comment": 9}}), [])
        first = False
        rust = self.root / "scripts/bare-refusals.json"
        rust.write_text('{"a.rs": {"count": 2, "reason": "needs keys"}}')
        self.known.write_text('{"a.py": {"comment": 2}, "b.py": {"comment": 1}}')
        git("add", ".")
        git("commit", "-m", "b")
        for known in (
            {"a.py": {"comment": 2}, "b.py": {"comment": 1}},
            {"c.py": {"comment": 3}},
            {"a.py": {"comment": 1}},
            {"a.py": {"comment": 2, "new-rule": 4}},
        ):
            with self.subTest(known):
                self.assertEqual(raised(known), [])
        grown = {"a.py": {"comment": 3, "excuse": 1}, "b.py": {"comment": 1}}
        self.assertEqual(
            [line.partition(": ")[2].partition(".")[0] for line in raised(grown)],
            ["comment 4, 3 at the merge base", "excuse 1, 0 at the merge base"],
        )
        self.known.write_text("{}")
        rust.write_text('{"a.rs": {"count": 1}, "b.rs": {"count": 1}}')
        self.assertEqual(CHECK["raised"](self.root, "main"), [
            "b.rs: 1 bare Rust refusals, 0 at the merge base."
        ])
        rust.write_text('{"a.rs": {"count": 3}}')
        self.assertEqual(CHECK["raised"](self.root, "main"), [
            "a.rs: 3 bare Rust refusals, 2 at the merge base."
        ])
        rust.write_text('{"a.rs": {"count": 1}}')
        self.assertEqual(CHECK["raised"](self.root, "main"), [])
        self.known.unlink()
        self.assertEqual(CHECK["raised"](self.root, "main"), [])

    def test_a_new_hit_makes_the_command_fail(self):
        replaced = {
            "source_files": lambda _: [],
            "source_hits": lambda *_: self.hits(1),
            "project_hits": lambda _: [],
            "related_checks": None,
            "relabelled_hits": lambda *_: [],
            "raised": lambda *_: ["comment 2, 1 at the merge base"],
        }
        main = CHECK["main"]
        saved = {name: main.__globals__[name] for name in replaced}
        self.addCleanup(main.__globals__.update, saved)
        self.addCleanup(setattr, sys, "argv", sys.argv)
        main.__globals__.update(replaced)
        sys.argv = ["check-code-rules.py"]
        listed = '{"a.py": {"comment": 1}}'
        for known, related, expected in (("{}", [], 1), (listed, [], 0), (listed, ["b"], 1)):
            self.known.write_text(known)
            main.__globals__["related_checks"] = lambda _, problems=related: problems
            with (
                contextlib.redirect_stderr(io.StringIO()),
                contextlib.redirect_stdout(io.StringIO()),
            ):
                self.assertEqual(main(), expected)
        main.__globals__["related_checks"] = lambda _: []
        sys.argv = ["check-code-rules.py", "--base", "main"]
        self.known.write_text(listed)
        with contextlib.redirect_stderr(io.StringIO()) as shown:
            self.assertEqual(main(), 1)
        self.assertEqual(shown.getvalue(), "comment 2, 1 at the merge base\n")

    def test_new_files_count_before_they_are_added_to_git(self):
        subprocess.run(["git", "init", "--quiet"], cwd=self.root, check=True)
        (self.root / ".gitignore").write_text("ignored.py\n")
        (self.root / "ignored.py").write_text("")
        (self.root / "new.py").write_text("")
        self.assertEqual(CHECK["source_files"](self.root), [".gitignore", "new.py"])


class LongFunctionRule(unittest.TestCase):
    def setUp(self):
        directory = tempfile.TemporaryDirectory()
        self.addCleanup(directory.cleanup)
        self.root = Path(directory.name)
        source = self.root / "runtime/src"
        source.mkdir(parents=True)
        (source / "lib.rs").write_text("mod sample;\n#[cfg(test)]\nmod support;\n")
        (source / "support.rs").write_text(long_function_source("test_file_body", 130))
        (source / "main.rs").write_text(long_function_source("main_root_body", 101))
        (source / "bin").mkdir()
        (source / "bin/tool.rs").write_text(long_function_source("binary_root_body", 101))
        sample = (
            long_function_source("exactly_one_hundred", 100)
            + long_function_source("over_limit", 101)
            + '#[cfg(any(test, feature = "localnet"))]\n'
            + long_function_source("localnet_body", 101)
            + "#[cfg(test)]\n"
            + long_function_source("direct_test_body", 130)
            + '#[cfg(all(test, feature = "localnet"))]\n'
            + long_function_source("test_feature_body", 130)
            + "#[cfg(test)]\nmod inline_tests {\n"
            + long_function_source("inline_test_body", 130)
            + "}\n"
        )
        (source / "sample.rs").write_text(sample)
        self.functions = LONG_FUNCTIONS.functions_over_limit(
            self.root,
            [
                "runtime/src/lib.rs",
                "runtime/src/sample.rs",
                "runtime/src/support.rs",
                "runtime/src/main.rs",
                "runtime/src/bin/tool.rs",
            ],
        )
        identifiers = [function.identifier for function in self.functions]
        path = self.root / LONG_FUNCTIONS.LIST
        path.parent.mkdir(parents=True)
        path.write_text(json.dumps(identifiers, indent=2) + "\n")

    def test_only_over_limit_production_functions_are_listed(self):
        self.assertEqual(
            [(function.identifier, function.lines) for function in self.functions],
            [
                ("runtime/src/bin/tool.rs#binary_root_body", 101),
                ("runtime/src/main.rs#main_root_body", 101),
                ("runtime/src/sample.rs#localnet_body", 101),
                ("runtime/src/sample.rs#over_limit", 101),
            ],
        )
        self.assertEqual(LONG_FUNCTIONS.function_hits(self.root, self.functions), [])

    def test_inline_and_nested_test_items_leave_production_features_visible(self):
        source = self.root / "runtime/src/sample.rs"
        source.write_text(
            '#[cfg(all(feature = "test", unix))]\n'
            + long_function_source("available", 101)
            + "#[test] fn wrapper() {\n"
            + long_function_source("nested", 101)
            + "}\n"
            + "#[cfg(test)] mod support {\n"
            + long_function_source("helper", 101)
            + "}\n"
        )
        items = LONG_FUNCTIONS.functions_over_limit(
            self.root, ["runtime/src/lib.rs", "runtime/src/sample.rs"]
        )
        self.assertEqual([item.identifier for item in items], ["runtime/src/sample.rs#available"])

    def test_each_active_entry_removal_fails_while_its_function_stays_long(self):
        original = [function.identifier for function in self.functions]
        for identifier in original:
            with self.subTest(identifier=identifier):
                smaller = [item for item in original if item != identifier]
                (self.root / LONG_FUNCTIONS.LIST).write_text(json.dumps(smaller))
                self.assertEqual(
                    LONG_FUNCTIONS.raised_functions(json.dumps(original), json.dumps(smaller)), []
                )
                self.assertTrue(
                    any(
                        hit.text.startswith(identifier)
                        for hit in LONG_FUNCTIONS.function_hits(self.root, self.functions)
                    )
                )
                shortened = [function for function in self.functions if function.identifier != identifier]
                self.assertEqual(LONG_FUNCTIONS.function_hits(self.root, shortened), [])
        (self.root / LONG_FUNCTIONS.LIST).write_text(json.dumps(original))

    def test_every_changed_or_added_entry_fails_against_the_base(self):
        original = [function.identifier for function in self.functions]
        for identifier in original:
            with self.subTest(identifier=identifier):
                path, _, name = identifier.partition("#")
                changed_id = f"{path}#{name}_changed"
                changed = sorted([item for item in original if item != identifier] + [changed_id])
                self.assertTrue(
                    any(
                        changed_id in problem
                        for problem in LONG_FUNCTIONS.raised_functions(
                            json.dumps(original), json.dumps(changed)
                        )
                    )
                )
                added_id = f"{path}#added_{name}"
                added = sorted([*original, added_id])
                self.assertTrue(
                    any(
                        added_id in problem
                        for problem in LONG_FUNCTIONS.raised_functions(
                            json.dumps(original), json.dumps(added)
                        )
                    )
                )

    def test_a_shrink_passes_after_each_function_drops_to_the_limit(self):
        original = [function.identifier for function in self.functions]
        (self.root / "runtime/src/sample.rs").write_text(
            long_function_source("exactly_one_hundred", 100)
            + long_function_source("over_limit", 100)
            + '#[cfg(any(test, feature = "localnet"))]\n'
            + long_function_source("localnet_body", 100)
        )
        (self.root / "runtime/src/main.rs").write_text(long_function_source("main_root_body", 100))
        (self.root / "runtime/src/bin/tool.rs").write_text(long_function_source("binary_root_body", 100))
        (self.root / LONG_FUNCTIONS.LIST).write_text("[]\n")
        self.assertEqual(LONG_FUNCTIONS.raised_functions(json.dumps(original), "[]"), [])
        files = [
            "runtime/src/lib.rs",
            "runtime/src/sample.rs",
            "runtime/src/support.rs",
            "runtime/src/main.rs",
            "runtime/src/bin/tool.rs",
        ]
        self.assertEqual(
            LONG_FUNCTIONS.function_hits(
                self.root, LONG_FUNCTIONS.functions_over_limit(self.root, files)
            ),
            [],
        )

    def test_every_allowlist_shape_field_is_checked(self):
        valid = [function.identifier for function in self.functions]
        shape = "expected a list of Rust function identifiers"
        order = "identifiers must be unique and sorted"
        for changed, reason in (
            ({"functions": valid}, shape),
            ([*valid, 42], shape),
            ([*valid, valid[0]], order),
            (list(reversed(valid)), order),
            (["runtime/src/../src/sample.rs#over_limit"], "invalid Rust function identifier"),
        ):
            with self.subTest(changed=changed), self.assertRaisesRegex(SOURCES.ToolError, reason):
                LONG_FUNCTIONS.parse_list(json.dumps(changed))

    def test_repository_list_matches_the_live_production_inventory(self):
        files = [str(path.relative_to(ROOT)) for path in (ROOT / "runtime/src").rglob("*.rs")]
        current = [function.identifier for function in LONG_FUNCTIONS.functions_over_limit(ROOT, files)]
        original = LONG_FUNCTIONS.parse_list((ROOT / LONG_FUNCTIONS.LIST).read_text())
        self.assertEqual(original, current)

    def test_cargo_library_main_and_binary_roots_are_scanned(self):
        roots = set(LONG_FUNCTIONS.production_roots(ROOT))
        self.assertTrue(
            {
                "runtime/src/lib.rs",
                "runtime/src/main.rs",
                "runtime/src/bin/noctium-assemble.rs",
                "runtime/src/bin/noctium-bundle.rs",
                "runtime/src/bin/noctium-replay.rs",
            }
            <= roots
        )

    def test_every_repository_entry_is_checked_for_change_add_and_removal(self):
        files = [str(path.relative_to(ROOT)) for path in (ROOT / "runtime/src").rglob("*.rs")]
        current = LONG_FUNCTIONS.functions_over_limit(ROOT, files)
        original = [function.identifier for function in current]
        with tempfile.TemporaryDirectory() as directory:
            isolated = Path(directory)
            allowlist = isolated / LONG_FUNCTIONS.LIST
            allowlist.parent.mkdir(parents=True)
            for identifier in original:
                with self.subTest(identifier=identifier):
                    path, _, name = identifier.partition("#")
                    changed_id = f"{path}#{name}_changed"
                    changed = sorted([item for item in original if item != identifier] + [changed_id])
                    self.assertTrue(
                        any(
                            changed_id in problem
                            for problem in LONG_FUNCTIONS.raised_functions(
                                json.dumps(original), json.dumps(changed)
                            )
                        )
                    )
                    added_id = f"{path}#added_{name}"
                    added = sorted([*original, added_id])
                    self.assertTrue(
                        any(
                            added_id in problem
                            for problem in LONG_FUNCTIONS.raised_functions(
                                json.dumps(original), json.dumps(added)
                            )
                        )
                    )
                    shrunk = [item for item in original if item != identifier]
                    allowlist.write_text(json.dumps(shrunk))
                    self.assertTrue(
                        any(
                            hit.text.startswith(identifier)
                            for hit in LONG_FUNCTIONS.function_hits(isolated, current)
                        )
                    )

    def test_the_merge_base_refuses_changed_and_new_exception_entries(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)

            def git(*words: str):
                identity = ["-c", "user.name=a", "-c", "user.email=a@example.invalid"]
                subprocess.run(["git", *identity, *words], cwd=root, check=True, capture_output=True)

            (root / "scripts/code_rules").mkdir(parents=True)
            (root / CHECK["CHECK"]).parent.mkdir(parents=True, exist_ok=True)
            (root / CHECK["CHECK"]).write_text((ROOT / CHECK["CHECK"]).read_text())
            functions_path = root / LONG_FUNCTIONS.LIST
            before = ["runtime/src/a.rs#first"]
            functions_path.write_text(json.dumps(before))
            (root / CHECK["KNOWN"]).write_text("{}\n")
            git("init", "-b", "main")
            git("add", ".")
            git("commit", "-m", "baseline")

            for now, expected in (
                (["runtime/src/a.rs#first_changed"], "first_changed"),
                ([*before, "runtime/src/b.rs#new"], "runtime/src/b.rs#new"),
            ):
                with self.subTest(now=now):
                    functions_path.write_text(json.dumps(sorted(now)))
                    problems = CHECK["raised"](root, "main")
                    self.assertTrue(any(expected in problem for problem in problems), problems)
            functions_path.write_text("[]\n")
            self.assertEqual(CHECK["raised"](root, "main"), [])
