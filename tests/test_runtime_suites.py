#!/usr/bin/env python3
from contextlib import redirect_stdout
import io
import json
from pathlib import Path
import runpy
import tempfile
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
CHECK = runpy.run_path(str(ROOT / "scripts/check-runtime-suites.py"))

MANIFEST = """[package]
name = "noctium-runtime"
version = "0.1.0"
edition = "2021"
[features]
localnet = []
[workspace]
"""
PLAIN = "#[test]\nfn adds() {}\n#[test]\nfn subtracts() {}\n"
IGNORED = '#[test]\n#[ignore = "requires fresh artifacts"]\nfn replays() {}\n'
LIVE = 'mod node {\n#[test]\n#[ignore = "needs a node"]\nfn finalizes() {}\n}\n'
CARGO = "cargo +1.100.0 test --locked"
NATIVE = '''replay = {"Inventory": dict}
def sort_checks(inventory):
    return {"rows": ["row_check"]}, {}
'''
NOTE = {"reason": "Needs a funded node.", "issue": 25}


class SnapshotCollections(unittest.TestCase):
    def test_every_collection_module_runs_in_plain(self):
        suite = "snapshot_collections"
        path = ROOT / "runtime/tests" / (suite + ".rs")
        tests = CHECK["rust"].inventory({suite: path})[suite]
        expected = {
            "adjacent_field_keys_preserve_false_and_absence_in_c_lookup",
            "bytes33_point_lookup_preserves_overwrite_and_final_octet",
            "checked_record_list_head_rejects_malformed_tail",
            "generic_receipt_point_lookup_validates_selected_record",
            "memo_membership_distinguishes_removed_record_and_retained_fields",
            "selected_nested_set_sizes_match_compact_across_removal",
            "selected_opaque_bytes_list_size_counts_present_empty_item",
        }
        self.assertCountEqual([test.name.split("::")[-1] for test in tests], expected)
        replay = runpy.run_path(str(ROOT / "scripts/replay-native-220.py"))
        locations = replay["test_locations"]()
        for name in expected:
            self.assertEqual(locations[name], [(suite, False, False)])
        lines = path.read_text().splitlines()
        for test in tests:
            self.assertEqual(lines[test.line].strip(), "let _guard = super::reserve_snapshot_work();")
        self.assertTrue(all(test.exists(set()) and not test.ignored for test in tests))
        registry = json.loads((ROOT / CHECK["REGISTRY"]).read_text())
        self.assertEqual(registry["suites"][suite], {"group": "plain"})


class Repository:
    """A small repository with a runtime crate, workflows and a suite list."""

    def __init__(self, root):
        self.root = Path(root)
        self.registry = {"version": 1, "groups": {}, "suites": {}, "scripts": {},
                         "tests": {}}
        self.write("runtime/Cargo.toml", MANIFEST)
        self.write("runtime/src/lib.rs", "")
        self.write("scripts/run-native-checks.py", NATIVE)
        self.steps = []

    def write(self, name, text):
        path = self.root / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(text)

    def suite(self, name, text):
        self.write(f"runtime/tests/{name}.rs", text)

    def problems(self, *steps):
        """Audit the repository with one workflow job that has these run steps."""
        workflow = {"jobs": {"job": {"steps": [{"run": step} for step in steps]}}}
        self.write(".github/workflows/ci.yml", json.dumps(workflow))
        self.write(CHECK["REGISTRY"], json.dumps(self.registry))
        return CHECK["audit"](self.root).problems


class RuntimeSuites(unittest.TestCase):
    def setUp(self):
        directory = tempfile.TemporaryDirectory()
        self.addCleanup(directory.cleanup)
        self.repo = Repository(directory.name)
        self.enterContext(patch.dict(CHECK["audit"].__globals__, paused_gap_problems=lambda *args: []))

    def assert_problem(self, expected, *steps):
        problems = self.repo.problems(*steps)
        self.assertEqual(len(problems), 1, problems)
        self.assertIn(expected, problems[0])

    def assert_unreadable(self, reason, *steps):
        with self.assertRaisesRegex(CHECK["CheckError"], reason):
            self.repo.problems(*steps)

    def test_web_library_does_not_count_as_the_runtime_library(self):
        command = CHECK["parse_cargo"]("web", ["--manifest-path", "runtime/web/Cargo.toml", "--lib"])
        self.assertEqual(command.suites, ["noctium-witness-web/--lib"])

    def test_unrun_suite_needs_a_job_or_a_listed_reason(self):
        self.repo.suite("sums", PLAIN)
        self.assert_problem("no job runs sums", "echo cargo")
        self.assertEqual(self.repo.problems(f"{CARGO} --test sums"), [])
        self.repo.registry["suites"]["sums"] = NOTE
        self.assertEqual(self.repo.problems("echo"), [])

    def test_the_program_fails_with_the_problems(self):
        self.repo.suite("sums", PLAIN)
        main, printed = CHECK["main"], io.StringIO()
        with patch.dict(main.__globals__, audit=lambda: CHECK["audit"](self.repo.root)), \
                patch("sys.argv", ["check-runtime-suites.py"]), redirect_stdout(printed):
            self.repo.problems(f"{CARGO} --test sums")
            main()
            self.assertIn("jobs run 1 of 1 suites", printed.getvalue())
            self.repo.problems("echo")
            with self.assertRaisesRegex(SystemExit, "no job runs sums"):
                main()
            self.assert_unreadable("name the suites", CARGO)
            with self.assertRaisesRegex(SystemExit, "name the suites"):
                main()

    def test_list_entry_needs_a_reason_and_an_issue_and_must_stay_true(self):
        self.repo.suite("sums", PLAIN)
        for entry in ({"reason": "Later."}, {"issue": 25}, {"reason": " ", "issue": 25}):
            self.repo.registry["suites"]["sums"] = entry
            self.assert_problem("needs a reason and an owner issue", "echo")
        self.repo.registry["suites"]["sums"] = NOTE
        self.assert_problem("listed as not run, but ci:job runs it", f"{CARGO} --test sums")
        self.repo.registry["suites"] = {"removed": NOTE}
        self.assert_problem("Cargo has no such suite", f"{CARGO} --test sums")

    def test_a_test_of_the_counter_crate_is_no_run_of_a_runtime_suite(self):
        self.repo.suite("sums", PLAIN)
        counter = f"{CARGO} --manifest-path scripts/localnet10/counter/Cargo.toml"
        self.assertEqual(self.repo.problems(f"{CARGO} --test sums", counter), [])
        self.assert_problem("no job runs sums", f"{counter} --test sums")
        self.assert_unreadable("name the suites that cargo test runs",
                               f"{CARGO} --manifest-path runtime/Cargo.toml")

    def test_filter_that_selects_nothing_fails(self):
        self.repo.suite("sums", PLAIN)
        self.repo.suite("more", PLAIN.replace("adds", "adds_more"))
        self.repo.registry["tests"] = {suite: [{"names": ["subtracts"], **NOTE}]
                                       for suite in ("sums", "more")}
        self.assertEqual(self.repo.problems(f"{CARGO} --test sums --test more adds"), [])
        self.assertEqual(self.repo.problems(f"{CARGO} --test sums --test more -- --exact "
                                            "adds adds_more"), [])
        self.repo.registry["tests"] = {}
        for selection in ("adds_more", "adds_more -- --skip more", "-- --exact add",
                          "-- --skip adds --skip subtracts"):
            problems = self.repo.problems(f"{CARGO} --test sums {selection}",
                                          f"{CARGO} --test sums --test more")
            self.assertEqual(problems, ["ci:job names sums but selects no test in it"])

    def test_a_listed_reason_does_not_hide_an_unrun_test(self):
        self.repo.suite("sums", "mod more;\n" + PLAIN + IGNORED)
        self.repo.write("runtime/tests/more/mod.rs", "\n" + PLAIN)
        self.repo.suite("listed", PLAIN)
        self.repo.registry["suites"]["listed"] = NOTE
        self.assertEqual(len(self.repo.problems(f"{CARGO} --test sums subtracts")), 1)
        printed = io.StringIO()
        with redirect_stdout(printed):
            CHECK["print_unrun"](CHECK["audit"](self.repo.root), self.repo.root)
        self.assertEqual(sorted(printed.getvalue().splitlines()), [
            "runtime/tests/listed.rs:2: listed adds",
            "runtime/tests/listed.rs:4: listed subtracts",
            "runtime/tests/more/mod.rs:3: sums more::adds",
            "runtime/tests/sums.rs:3: sums adds",
            "runtime/tests/sums.rs:8: sums replays",
        ])

    def unrun_after(self, note):
        """Audit one live test with this entry. Return the problems and the unrun tests."""
        self.repo.suite("live", LIVE)
        self.repo.registry["suites"]["live"] = {**NOTE, **note}
        problems = self.repo.problems("echo")
        return problems, [test.name for _, test in CHECK["audit"](self.repo.root).unrun_tests()]

    def test_a_live_test_counts_as_started_only_by_a_program_that_starts_it(self):
        starts = {
            "run.py": 'CASE = "node::finalizes"\nrun(\n    "finalizes",\n)\n',
            "near.py": 'skip_build = True\nif skip_build:\n    run("node::finalizes")\n',
            "near.mjs": "const skipBuild = true; if (skipBuild === true) run('finalizes');\n",
            "near.sh": "SKIP_BUILD=1 cargo test -- --exact node::finalizes\n",
            "run.mjs": "const url = 'http://localhost'; run('node::finalizes');\n",
            "run.sh": "cargo test --lib -- --exact node::finalizes  # start\n",
            "run.json": json.dumps({"receipt": {"test": "finalizes", "program": "live"}}),
            "with.json": json.dumps({"receipt": {"test": "other", "program": "live",
                                                 "with": ["finalizes"]}}),
        }
        for name, text in starts.items():
            self.repo.write(f"scripts/{name}", text)
            with self.subTest(name):
                self.assertEqual(self.unrun_after({"startedBy": f"scripts/{name}"}), ([], []))
        self.assertEqual(self.unrun_after({}), ([], ["node::finalizes"]))

    def test_a_program_that_does_not_start_the_live_test_is_refused(self):
        outside = "does not name it outside comments and skip lists"
        recipe = {"test": "finalizes", "program": "live"}
        wrong = {
            "none.py": ("", outside),
            "longer.py": ('run("node::finalizes_twice")\n', outside),
            "comment.py": ("run()  # finalizes\n", outside),
            "docstring.py": ('"""Run finalizes."""\ndef run():\n    "finalizes"\n', outside),
            "option.py": ('run("--skip", "node::finalizes")\n', outside),
            "list.py": ('SKIPPED = [\n    "other",\n    "finalizes",\n]\n', outside),
            "typed.py": ('SKIPPED: frozenset[str] = frozenset({"finalizes"})\n', outside),
            "call.py": ('SKIP = set(["finalizes"])\nSKIP |= {"finalizes"}\n', outside),
            "nested.py": ('SKIPPED = {"a": {"x"}, "finalizes": "why"}\n', outside),
            "bracket.py": ('SKIPPED = ["a[0]", "finalizes"]\n', outside),
            "update.py": ('skipped.update(["finalizes"])\n', outside),
            "keyword.py": ('run("all", skip=["a[0]", "finalizes"])\n', outside),
            "entry.py": ('run({"skip": ["other", "finalizes"]})\n', outside),
            "comment.mjs": ("run('all'); // finalizes\n/* finalizes */\n", outside),
            "list.mjs": ("const skip = ['node::finalizes'];\n", outside),
            "set.mjs": ("const skipped = new Set([\n  'a[0]', 'finalizes',\n]);\n", outside),
            "comment.sh": ("run all # finalizes\n", outside),
            "option.sh": ("cargo test -- --skip node::finalizes\n", outside),
            "list.sh": ('SKIP="other finalizes"\nskipped+=(other finalizes)\n', outside),
            "suite.json": (json.dumps({"a": {**recipe, "program": "other"}}), "has no recipe"),
            "client.json": (json.dumps({"a": {**recipe, "client": "node"}}), "has no recipe"),
            "page.md": ("finalizes", "is no program or recipe list"),
        }
        for name, (text, reason) in wrong.items():
            self.repo.write(f"scripts/{name}", text)
            with self.subTest(name):
                problems, unrun = self.unrun_after({"startedBy": f"scripts/{name}"})
                self.assertEqual(unrun, ["node::finalizes"])
                self.assertEqual(len(problems), 1, problems)
                self.assertIn(f"live node::finalizes has a wrong startedBy: scripts/{name} "
                              f"{reason}", problems[0])
        problems, unrun = self.unrun_after({"startedBy": "scripts/missing.py"})
        self.assertEqual(unrun, ["node::finalizes"])
        self.assertEqual(len(problems), 1, problems)
        self.assertIn("scripts/missing.py does not exist", problems[0])

    def test_skipped_and_listed_tests_can_name_their_program_too(self):
        self.repo.suite("sums", PLAIN + IGNORED)
        self.repo.write("scripts/run.sh", "cargo test subtracts replays\n")
        note = {**NOTE, "startedBy": "scripts/run.sh"}
        self.repo.registry["groups"]["plain"] = {"pending": NOTE}
        self.repo.registry["suites"]["sums"] = {
            "group": "plain", "only": ["adds"], "skip": {"subtracts": note}}
        self.repo.registry["tests"]["sums"] = [{"names": ["replays"], **note}]
        self.assertEqual(self.repo.problems(f"{CARGO} --test sums adds"), [])
        self.assertEqual(CHECK["audit"](self.repo.root).unrun_tests(), [])
        self.repo.write("scripts/run.sh", "cargo test subtracts\n")
        self.assert_problem("sums replays has a wrong startedBy", f"{CARGO} --test sums adds")

    def test_a_missing_cargo_is_named(self):
        with patch.dict("os.environ", PATH=""), \
                self.assertRaisesRegex(CHECK["rust"].InventoryError, "cargo is not on PATH"):
            CHECK["rust"].cargo_targets(self.repo.root)

    def test_tests_that_a_job_leaves_out_are_counted(self):
        self.repo.suite("sums", PLAIN + IGNORED)
        self.repo.suite("listed", PLAIN)
        self.repo.registry["suites"]["listed"] = NOTE

        def missed(*steps):
            self.repo.problems(*steps)
            coverage = CHECK["audit"](self.repo.root)
            self.assertEqual(coverage.missed_tests("listed"), [])
            return [t.name for s in coverage.suites for t in coverage.missed_tests(s)]

        whole = f"{CARGO} --test sums"
        self.assertEqual(missed(f"{whole} adds"), ["subtracts", "replays"])
        self.assertEqual(missed(f"{whole} adds", f"{whole} subtracts"), ["replays"])
        self.assertEqual(missed(f"{whole} -- --include-ignored"), [])
        # Two places that each run a part of one suite leave out only what neither runs.
        self.repo.suite("rows", PLAIN + "#[test]\nfn row_check() {}\n")
        self.assertEqual(missed(f"{whole} -- --include-ignored", f"{CARGO} --test rows adds",
                                "python3 -B scripts/run-native-checks.py"), ["subtracts"])

    def test_tests_that_two_places_run_are_reported_but_accepted(self):
        self.repo.suite("sums", PLAIN)
        self.repo.suite("rows", "#[test]\nfn row_check() {}\n")
        self.repo.registry["groups"]["plain"] = {}
        self.repo.registry["suites"]["sums"] = {"group": "plain", "only": ["adds"]}
        runner = "python3 scripts/run-native-checks.py"
        steps = [runner, f"{runner} --group plain", f"{CARGO} --test sums subtracts"]
        self.assertEqual(self.repo.problems(*steps), [])
        self.assertEqual(CHECK["audit"](self.repo.root).repeated_tests(), {})
        steps.append(f"{CARGO} --test sums --test rows")
        self.assertEqual(self.repo.problems(*steps), [])
        self.assertEqual(CHECK["audit"](self.repo.root).repeated_tests(),
                         {("ci:job", "ci:job plain"): ["sums adds"],
                          ("ci:job", "ci:job rows"): ["rows row_check"]})

    def test_test_that_a_job_leaves_out_needs_a_group_or_a_reason(self):
        self.repo.suite("sums", PLAIN + IGNORED)
        steps = f"{CARGO} --test sums adds", f"{CARGO} --test sums -- --ignored"
        self.assert_problem("no job runs 1 tests of sums, such as subtracts", *steps)
        notes = self.repo.registry["tests"]
        for note in ({"reason": "Later."}, {"issue": 25}):
            notes["sums"] = [{"names": ["subtracts"], **note}]
            self.assert_problem("subtracts needs a reason and an owner issue", *steps)
        notes["sums"] = [{"names": ["subtracts"], **NOTE}]
        self.assertEqual(self.repo.problems(*steps), [])
        for stale in ("adds", "removed"):
            notes["sums"][0]["names"] = ["subtracts", stale]
            self.assert_problem(f"sums {stale} is listed as not run", *steps)
        del notes["sums"]
        notes["other"] = [{"names": ["adds"], **NOTE}]
        problems = self.repo.problems(*steps)
        self.assertIn("other adds is listed as not run", problems[0])

        # A pending group explains the test, and a note for it is then stale.
        notes.clear()
        self.repo.registry["groups"]["plain"] = {"pending": NOTE}
        self.repo.registry["suites"]["sums"] = {"group": "plain", "only": ["subtracts"]}
        self.assertEqual(self.repo.problems(*steps), [])
        self.repo.registry["suites"]["sums"] = {"group": "plain", "skip": {"subtracts": NOTE}}
        self.assertEqual(self.repo.problems(*steps), [])
        notes["sums"] = [{"names": ["subtracts"], **NOTE}]
        self.assert_problem("sums subtracts is listed as not run", *steps)

    def test_suite_can_give_different_tests_to_different_groups(self):
        self.repo.suite("sums", PLAIN + IGNORED)
        groups = self.repo.registry["groups"]
        groups.update(plain={}, keyed={})
        entries = [{"group": "plain", "only": ["adds"]},
                   {"group": "keyed", "only": ["replays", "subtracts"]}]
        self.repo.registry["suites"]["sums"] = entries
        plain, keyed = (f"python3 scripts/run-native-checks.py --group {g}" for g in groups)
        self.assertEqual(self.repo.problems(plain, keyed), [])
        coverage = CHECK["audit"](self.repo.root)
        self.assertEqual({place.split()[-1]: sorted(tests) for place, tests
                          in coverage.jobs["sums"].items()},
                         {"plain": ["adds"], "keyed": ["replays", "subtracts"]})
        entries[1]["only"] = ["replays"]
        self.assert_problem("no job runs 1 tests of sums, such as subtracts", plain, keyed)
        entries[1]["only"] = ["replays", "subtracts", "removed"]
        self.assert_problem("group keyed names removed, which is no test", plain, keyed)
        entries[1]["only"] = ["removed"]
        self.assertIn("group keyed selects no test in sums", self.repo.problems(plain, keyed))
        entries[1] = NOTE
        self.assertIn("sums is listed as not run", self.repo.problems(plain)[0])

    def test_all_ignored_suite_needs_a_flag(self):
        self.repo.suite("replay", IGNORED)
        for flag in ("--ignored", "--include-ignored"):
            self.assertEqual(self.repo.problems(f"{CARGO} --test replay -- {flag}"), [])
        problems = self.repo.problems(f"{CARGO} --test replay")
        self.assertIn("setting leaves out", problems[0])
        self.assertIn("no job runs replay", problems[1])
        self.repo.suite("replay", PLAIN)
        self.assertIn("setting leaves out",
                      self.repo.problems(f"{CARGO} --test replay -- --ignored")[0])

    def test_features_decide_which_tests_exist(self):
        self.repo.suite("funded", '#![cfg(all(feature = "localnet", unix))]\n' + PLAIN)
        self.assertEqual(self.repo.problems(f"{CARGO} --features localnet --test funded"), [])
        self.assertIn("selects no test", self.repo.problems(f"{CARGO} --test funded")[0])

    def test_command_forms(self):
        self.repo.suite("sums", PLAIN)
        whole = f"if true; then\n  VALUE=1 {CARGO} \\\n    --test sums | tee log\nfi"
        self.assertEqual(self.repo.problems(whole), [])
        self.assert_problem("no job runs 1 tests of sums, such as subtracts",
                            f"name=adds\n{CARGO} --test sums \"$name\" -- --exact")
        for step in (f"# {CARGO} --test sums", f"{CARGO} --test sums --no-run",
                     f"{CARGO} --test sums -- --list"):
            self.assert_problem("no job runs sums", step)
        self.assert_problem("names other, which has no tests",
                            f"{CARGO} --test sums --test other")
        for words, reason in ((" --test sums \"$unknown\"", "cannot read the value of .unknown"),
                              ("", "name the suites that cargo test runs"),
                              (" --test sums --new", "cannot read cargo test option --new"),
                              (" --test sums -- --new", "cannot read test option --new")):
            self.assert_unreadable(reason, CARGO + words)

    def test_loop_runs_a_command_for_each_word(self):
        self.repo.suite("sums", PLAIN)
        self.repo.suite("products", PLAIN)
        loop = (f'for expected in sums:2 \\\n    products:2; do\n'
                f'  {CARGO} --test "${{expected%:*}}" | tee log\ndone')
        self.assertEqual(self.repo.problems(loop), [])
        plain = f"for suite in sums; do\n  {CARGO} --test $suite\n  {CARGO} --test ${{suite}}\ndone"
        self.assert_problem("no job runs products", plain)
        for words in ("$(ls)", "sums:2; echo"):
            self.assert_unreadable("cannot read the value of .", loop.replace("sums:2", words))
        self.assert_unreadable("cannot read the value of .expected",
                               f'{loop}\n{CARGO} --test "$expected"')

    def test_a_script_in_a_list_of_braces_is_read(self):
        self.repo.suite("sums", PLAIN)
        self.repo.write("tests/test_a.py", "print(1)\n")
        self.repo.write("tests/test_b.py", f"{CARGO} --test sums adds\n")
        for names in ("test_{a,b}", "{test_a,test_b}", "{x,tes{s,t_{a,b}}}"):
            problems = self.repo.problems(f"python3 -B -m unittest tests/{names}.py")
            self.assertIn("tests/test_b.py runs cargo test for ci:job", problems[0], names)

    def test_script_that_runs_cargo_must_be_listed_with_its_tests(self):
        self.repo.suite("sums", PLAIN)
        self.repo.write("scripts/outer.sh", "bash scripts/inner.sh\n")
        self.repo.write("scripts/inner.sh", f"{CARGO} --test sums adds\n")
        call = "bash scripts/outer.sh"
        self.assertIn("scripts/inner.sh runs cargo test for ci:job", self.repo.problems(call)[0])
        listed = self.repo.registry["scripts"]
        listed["scripts/inner.sh"] = {"runs": {"sums": ["adds"]}}
        self.assert_problem("no job runs 1 tests of sums, such as subtracts", call)
        self.assertIn("no job runs it", self.repo.problems("echo")[0])
        for names in (["subtracts"], ["missing"], ["cargo"]):
            listed["scripts/inner.sh"] = {"runs": {"sums": names}}
            self.assert_unreadable("is not a test that the script names", call)
        listed["scripts/inner.sh"] = {"runs": {}}
        self.assert_unreadable("give a reason why this script runs no test", call)
        listed["scripts/inner.sh"]["reason"] = "The job uses its check mode."
        self.assert_problem("no job runs sums", call)

    def test_native_check_runner_covers_rows_and_groups(self):
        self.repo.suite("rows", "#[test]\nfn row_check() {}\n")
        self.repo.suite("sums", PLAIN)
        rows = "python3 scripts/run-native-checks.py --shard 1/1"
        group = "python3 scripts/run-native-checks.py --group plain"
        self.repo.registry["suites"]["sums"] = {"group": "plain"}
        self.repo.registry["groups"]["plain"] = {}
        self.assertEqual(self.repo.problems(rows, group), [])
        self.assert_problem("no job runs group plain", rows)
        self.assert_problem("no job runs group plain", rows, f"{group} --list")
        for idle in ("--list", "--update"):
            self.assert_problem("no job runs rows", f"{rows} {idle}", group)
        self.repo.registry["groups"]["plain"]["pending"] = NOTE
        self.assertEqual(self.repo.problems(rows), [])
        self.assert_problem("Remove its pending note", rows, group)
        self.repo.registry["suites"]["sums"]["skip"] = {"adds": {"reason": "Slow."}}
        self.assert_problem("skips adds", rows)
        self.repo.registry["suites"]["sums"]["skip"] = {"removed": NOTE}
        self.assert_problem("skips removed", rows)
        self.repo.registry["suites"]["sums"] = {"group": "other"}
        self.assert_problem("unknown group other", rows)

    def test_group_needs_the_features_that_its_suites_use(self):
        self.repo.suite("funded", '#![cfg(feature = "localnet")]\n' + PLAIN)
        self.repo.registry["suites"]["funded"] = {"group": "live"}
        self.repo.registry["groups"]["live"] = {"feature": "localnet"}
        group = "python3 scripts/run-native-checks.py --group live"
        self.assertEqual(self.repo.problems(group), [])
        self.assert_problem("runs unknown group dead", group, group.replace("live", "dead"))
        self.repo.registry["suites"]["funded"]["skip"] = {"adds": NOTE, "subtracts": NOTE}
        self.assert_problem("selects no test in funded", group)
        self.repo.registry["suites"]["funded"] = {"group": "live"}
        self.repo.registry["groups"]["live"] = {}
        self.assert_problem("selects no test in funded", group)
        self.repo.suite("funded", '#![cfg(not(feature = "localnet"))]\n' + PLAIN)
        self.assertEqual(self.repo.problems(group), [])


if __name__ == "__main__":
    unittest.main()
