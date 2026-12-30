"""Exercise the selection, sharding and result checks of the native check runner."""
import argparse
import io
import json
import os
from contextlib import redirect_stdout
from pathlib import Path
import re
import runpy
import sys
import tempfile
from types import SimpleNamespace
import unittest
from unittest.mock import Mock, patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))
import native_preflight as preflight

ROOT = Path(__file__).resolve().parents[1]
runner = runpy.run_path(str(ROOT / "scripts/run-native-checks.py"))
SCOPE = runner["main"].__globals__
EMIT = {"env": {"DIR": {"tree": {"": {"emit": "tests/A.lean", "roles": []}}}}}


def inventory(tests, targets=None, **locations):
    rows = {"R": {"observation": {"checks": [*locations, "unknown"]}}}
    recipes = {"scripts": {"scripted": {}}, "tests": tests, "targets": targets or {}}
    return SimpleNamespace(rows=rows, recipes=recipes,
                           locations={k: v if isinstance(v, list) else [v]
                                      for k, v in locations.items()})


class NativePreflight(unittest.TestCase):
    def test_preflight_keeps_a_separate_checkout_target(self):
        with tempfile.TemporaryDirectory() as folder, patch.dict(os.environ, CARGO_TARGET_DIR="other"):
            with patch.object(runpy, "run_path", side_effect=RuntimeError("before native checks")), \
                    self.assertRaisesRegex(RuntimeError, "before native checks"):
                preflight.run(Path(folder), set())
            self.assertEqual(Path(os.environ["CARGO_TARGET_DIR"]), ROOT / "runtime/target/native-preflight")

    def test_source_and_program_select_only_their_dependencies(self):
        rows = runner["replay"]["Inventory"]()
        for change in ("tests/BooleanGates.lean", "runtime/tests/native_boolean_gates.rs"):
            outputs, checks, groups = preflight.select(runner, rows, {ROOT / change})
            self.assertEqual(set(checks), {"native_boolean_gates"})
            self.assertEqual({o["source"] for o in outputs.values()}, {"tests/BooleanGates.lean"})
            self.assertIn("typed_boolean_gates_bind_truth_tables_and_eager_assertions", checks["native_boolean_gates"])
            self.assertFalse(groups)
        outputs, checks, groups = preflight.select(runner, rows, {ROOT / "tests/ReadableNominalFieldWitness.lean"})
        self.assertEqual(list(groups.get("emitted", {})), ["nominal_field_witness"])
        self.assertFalse(checks)
        self.assertFalse(outputs)

    def test_a_binary_with_its_own_tests_is_a_suite(self):
        suite = "--bin noctium-replay"
        source = ROOT / "runtime/src/bin/noctium-replay/state_layout_limits_tests.rs"
        rows = runner["replay"]["Inventory"]()
        _, _, groups = preflight.select(runner, rows, {source})
        self.assertIn(suite, groups["emitted"])
        ran = {"ok": True, "code": 0, "passed": 1, "tests": {"a": "ok"}, "seconds": 1, "log": source}
        with patch.dict(runner["replay"], run_program=Mock(return_value=ran)):
            runner["run_suite"](Mock(inventory=rows), suite, {"env": {}}, [])
            self.assertEqual(runner["replay"]["run_program"].call_args.args[3], ["--bin", "noctium-replay"])

    def test_localnet_node_code_selects_every_native_row(self):
        rows = runner["replay"]["Inventory"]()
        folder = ROOT / "runtime/src/localnet"

        def selected(name):
            return tuple(map(len, preflight.select(runner, rows, {folder / name})))

        every = tuple(map(len, preflight.select(runner, rows, {ROOT / "runtime/src/client.rs"})))
        self.assertGreater(min(every), 0)
        self.assertEqual(selected("shielded_call.rs"), every)
        self.assertEqual(selected("stub_node.rs"), (0, 0, 0))
        facade = folder.with_suffix(".rs").read_text()
        node = re.findall(r"^(?<!#\[cfg\(test\)\]\n)mod (\w+);", facade, re.M)
        node_files = {folder / f"{name}.rs" for name in node} | {folder / "tests.rs"}
        node_files |= set((folder / "tests").glob("*.rs"))
        self.assertIn(folder / "shielded_call.rs", node_files)
        self.assertFalse(node_files & preflight.separate_localnet_tests(ROOT))

    def test_live_test_source_selects_offline_witness_consumers(self):
        rows = runner["replay"]["Inventory"]()
        outputs, checks, groups = preflight.select(runner, rows, {ROOT / preflight.PAIR})
        self.assertIn("TypedWitness.PairWitness.claim.zkir", {p.name for p in outputs})
        self.assertIn("witness_control", checks)
        self.assertIn("witness_host", groups["plain"])
        self.assertNotIn("typed_witness_localnet", checks)

    def test_stale_fixture_is_replaced_before_rust_compilation(self):
        with tempfile.TemporaryDirectory() as folder:
            root = Path(folder)
            target, fresh = root / "BooleanGates.truthTable.zkir", root / "fresh"
            target.write_bytes(b"old")
            fresh.write_bytes(b"current")
            replay = runner["replay"] | {"ROOT": root}
            with redirect_stdout(io.StringIO()) as output:
                self.assertEqual(preflight.replace_stale(replay, {target: fresh}), 1)
            self.assertEqual(target.read_bytes(), fresh.read_bytes())
            self.assertIn(f"{target.name} expected {replay['sha256'](b'current')}, "
                          f"found {replay['sha256'](b'old')}", output.getvalue())
            self.assertIn("scripts/replay-native-220.py committed --update", output.getvalue())

    def test_pair_pin_names_contract_both_digests_and_builder(self):
        preflight.check_pair(ROOT)
        with tempfile.TemporaryDirectory() as folder:
            root = Path(folder)
            for name in (preflight.PAIR, preflight.PINS):
                (root / name).parent.mkdir(parents=True, exist_ok=True)
                (root / name).write_bytes((ROOT / name).read_bytes())
            source = root / preflight.PAIR
            expected = source.read_text().split('const MANIFEST: &str = "')[1].split('"')[0]
            source.write_text(source.read_text().replace(expected, "0" * 64))
            with self.assertRaisesRegex(ValueError, f"TypedWitness.PairWitness.claim manifest expected {expected}, "
                                        f"found {'0' * 64}.*build-sdk-pair-deployments.py"):
                preflight.check_pair(root)

    def test_live_program_must_list_shared_path_module(self):
        original = preflight.live_inputs.program_files
        missing = "runtime/tests/guarded_witness/impact.rs"

        def omit(root, program):
            return original(root, program) - {missing}

        with patch.object(preflight.live_inputs, "program_files", omit):
            with self.assertRaisesRegex(ValueError, f"typed_witness_localnet: .*{missing}"):
                preflight.check_live(ROOT)


class Selection(unittest.TestCase):
    def test_only_other_inputs_exclude_a_check(self):
        needs = runner["other_inputs"]
        for item in ({"env": {"O": {"compact": "o.mjs", "arguments": ["{x}"]}}}, EMIT,
                     {"env": {"C": {"external": "COMPACTC"}}},
                     {"tree": {"": {"script": "s"}}}):
            self.assertEqual(needs(item), set(), item)
        for item, reason in (({"external": "K7_SRS"}, "K7_SRS"), ({"keys": {}}, "fresh proof keys"),
                             ({"assemble": "a"}, "fresh proof keys"),
                             ({"tree": {"x": {"external": "K7_SRS"}}}, "K7_SRS"),
                             ({"list": [{"external": "K7_SRS"}]}, "K7_SRS")):
            self.assertEqual(needs({"env": {"X": item}}), {reason}, item)

    def test_each_check_is_selected_or_has_a_reason(self):
        proof = {"env": {"SRS": {"external": "K7_SRS"}}}
        rows = inventory(
            {"emitted": EMIT, "proved": proof}, {"mixed": proof},
            plain=("a", False, False), emitted=("a", True, False), proved=("a", True, False),
            no_recipe=("a", True, False), live=("a", False, True), scripted=("a", False, False),
            twice=[("a", False, False), ("b", False, False)],
            free=("mixed", False, False), needs=("mixed", True, False))
        checks, excluded = runner["sort_checks"](rows)
        self.assertEqual(checks, {"a": ["emitted", "plain"], "mixed": ["free"]})
        self.assertEqual(rows.recipes["tests"]["free"], {"env": {}})
        self.assertEqual(excluded, {
            "live": "needs a development ledger", "needs": "needs K7_SRS",
            "no_recipe": "needs inputs that no recipe gives", "proved": "needs K7_SRS",
            "scripted": "a script, not a Rust test", "twice": "2 tests of this name",
            "unknown": "no Rust test of this name"})
        self.assertEqual(runner["listing"]({"a": ["y", "x"]}, {"n": "why", "m": "because"}),
                         "run a y\nrun a x\nskip m: because\nskip n: why\n")

    def test_shards_cover_every_program_once(self):
        checks = {f"p{n}": ["x"] * n for n in range(1, 12)}
        for count in (1, 3, 4):
            shards = [runner["shard_programs"](checks, k, count) for k in range(1, count + 1)]
            self.assertEqual(sorted(p for s in shards for p in s), sorted(checks))
            sizes = [sum(len(checks[p]) for p in s) for s in shards]
            self.assertLessEqual(max(sizes) - min(sizes), 3)

    def test_shard_argument(self):
        self.assertEqual(runner["shard"]("2/4"), (2, 4))
        for text in ("0/4", "5/4"):
            with self.assertRaisesRegex(argparse.ArgumentTypeError, f"^no shard {text}$"):
                runner["shard"](text)


class Results(unittest.TestCase):
    def check(self, step, name="module::one"):
        def named_test(_):
            if isinstance(step, Exception):
                raise step
            return [], {"log": "log", **step}
        with tempfile.TemporaryDirectory() as state:
            (Path(state) / "log").write_text("the log")
            with patch.dict(SCOPE["replay"], STATE=Path(state)):
                return runner["check"](SimpleNamespace(named_test=named_test), name)

    def test_another_module_or_extra_test_is_refused(self):
        for tests in ({"other::one": "ok"}, {"module::one": "ok", "two": "ok"}):
            with self.subTest(tests=tests):
                self.assertIsNotNone(self.check({"ok": True, "tests": tests, "reused": False})[0])

    def test_an_earlier_pass_is_reported_as_reused(self):
        for reused in (False, True):
            step = {"ok": True, "tests": {"one": "ok"}, "reused": reused}
            self.assertEqual(self.check(step, "one"), (None, reused))

    def test_only_a_passing_run_of_the_named_test_counts(self):
        passing = {"ok": True, "tests": {"deep::module::one": "ok"}, "reused": False}
        self.assertEqual(self.check(passing, "deep::module::one"), (None, False))
        for step in ({"ok": False, "tests": {"one": "ok"}}, {"ok": True, "tests": {}},
                     {"ok": True, "tests": {"other": "ok"}},
                     {"ok": True, "tests": {"one": "ignored"}}):
            self.assertIn("the log", self.check(step)[0])
        self.assertEqual(self.check(SCOPE["replay"]["ReplayError"]("no input")),
                         ("no input", False))

    LISTED = "run a first\nrun b second\nskip unknown: no Rust test of this name\n"

    def main(self, *arguments, result=(2, 0, []), listed=LISTED):
        rows = inventory({}, first=("a", False, False), second=("b", False, False))
        output = io.StringIO()
        with tempfile.TemporaryDirectory() as folder:
            path = Path(folder) / "list.txt"
            path.write_text(listed)
            with patch("sys.argv", ["run", *arguments]), redirect_stdout(output), \
                    patch.dict(SCOPE["replay"], Inventory=lambda: rows), \
                    patch.dict(SCOPE, run_checks=lambda *_: result, LIST=path):
                SCOPE["main"]()
            return output.getvalue(), path.read_text()

    def test_empty_row_shard_is_refused(self):
        with self.assertRaisesRegex(SystemExit, "nothing to run"):
            self.main("--shard", "3/3", result=(0, 0, []))

    def test_every_selected_check_must_pass(self):
        self.assertIn("2 of 2 checks ran and passed; 0 reused", self.main()[0])
        self.assertIn("1 of 2 checks ran and passed; 1 reused", self.main(result=(1, 1, []))[0])
        self.assertIn("1 of 2 checks in 1 test programs; 1 other",
                      self.main("--shard", "1/2", result=(1, 0, []))[0])
        for result in ((1, 0, []), (1, 0, ["second"]), (0, 1, ["second"])):
            with self.assertRaisesRegex(SystemExit, "checks failed"):
                self.main(result=result)

    def test_a_changed_selection_is_named_even_when_the_count_is_equal(self):
        for old, new in (("run b second", "run b another"), ("run a", "run c"),
                         ("skip unknown: no", "skip unknown: one"), ("run a first\n", "")):
            listed = self.LISTED.replace(old, new)
            for mode in ([], ["--list"]):
                with self.assertRaisesRegex(SystemExit, "Review the changed checks") as stopped:
                    self.main(*mode, listed=listed)
                self.assertIn(f"+{old}".strip(), str(stopped.exception))

    def test_list_runs_nothing_and_update_rewrites_the_list(self):
        broken = (0, 0, ["bug"])
        self.assertIn(self.LISTED, self.main("--list", result=broken)[0])
        self.assertEqual(self.main("--update", listed="", result=broken)[1], self.LISTED)

    def test_passes_reuses_and_failures_are_counted_apart(self):
        outcomes = {"new": (None, False), "old": (None, True), "bad": ("broken", False)}
        output = io.StringIO()
        with tempfile.TemporaryDirectory() as state, redirect_stdout(output), \
                patch.dict(SCOPE["replay"], STATE=Path(state), Runner=lambda *_: None), \
                patch.dict(SCOPE, build=lambda *_: None, check=lambda _, name: outcomes[name]):
            self.assertEqual(runner["run_checks"](None, {"a": list(outcomes)}, ["a"]),
                             (1, 1, ["bad"]))
        self.assertEqual(output.getvalue(), "passed new\nreused old\nFAILED bad\nbroken\n")


class Groups(unittest.TestCase):
    """Run groups of two suites through a stand-in for cargo."""

    def setUp(self):
        directory = tempfile.TemporaryDirectory()
        self.addCleanup(directory.cleanup)
        self.state = Path(directory.name)
        (self.state / "log").write_text("the log")
        source = self.state / "suite.rs"
        source.write_text("#[test]\nfn runs() {}\n#[test]\n#[ignore]\nfn needs_input() {}\n"
                          '#[cfg(feature = "localnet")]\n#[test]\nfn funded() {}\n')
        self.suites = {"one": {"group": "g", "env": {"NOCTIUM_X": "given"}},
                       "two": {"group": "g"}, "far": {"group": "other"}}
        self.groups = {"g": {}, "other": {"feature": "localnet"}}
        self.outcomes = {"needs_input": "ok", "runs": "ok"}
        self.ok, self.calls = True, []
        self.sources = {name: source for name in self.suites}

    def run_program(self, suite, arguments, options, targets):
        self.calls.append((suite, arguments, options, targets, SCOPE["os"].environ["NOCTIUM_X"]))
        passed = list(self.outcomes.values()).count("ok")
        return {"ok": self.ok and passed > 0, "code": 0 if self.ok else 101, "passed": passed,
                "tests": self.outcomes, "log": "log", "seconds": 1}

    def main(self, *arguments):
        (self.state / "suites.json").write_text(
            json.dumps({"groups": self.groups, "suites": self.suites}))
        rows = SimpleNamespace(recipes={"targets": {"two": {"env": {"NOCTIUM_X": "recipe"}}}})
        output = self.output = io.StringIO()
        with patch("sys.argv", ["run", *arguments]), redirect_stdout(output), \
                patch.dict(SCOPE["replay"], STATE=self.state, Inventory=lambda: rows,
                           Runner=self.fake_runner, run_program=self.run_program), \
                patch.dict(SCOPE, ROOT=self.state, SUITES=self.state / "suites.json",
                           build=lambda *_: None), \
                patch.object(SCOPE["rust"], "cargo_targets", lambda: self.sources):
            SCOPE["main"]()
        return output.getvalue()

    @staticmethod
    def fake_runner(inventory, scratch, selected):
        return SimpleNamespace(inventory=inventory, scratch=scratch, value=lambda value, _: value)

    def test_runs_whole_suites_with_their_listed_or_row_inputs(self):
        output = self.main("--group", "g")
        self.assertIn("passed one: 2 of 2 tests passed", output)
        self.assertEqual([(c[0], c[1], c[4]) for c in self.calls],
                         [("one", ["--include-ignored", "--exact"], "given"),
                          ("two", ["--include-ignored", "--exact"], "recipe")])
        self.assertEqual({tuple(c[2]) for c in self.calls},
                         {tuple(SCOPE["replay"]["BUILD_OPTIONS"])})
        self.assertNotIn("NOCTIUM_X", SCOPE["os"].environ)

    def test_group_sets_the_feature(self):
        self.suites["far"]["env"] = {"NOCTIUM_X": ""}
        self.outcomes = {"funded": "ok", "needs_input": "ok", "runs": "ok"}
        self.main("--group", "other")
        self.assertEqual(self.calls[0][2],
                         [*SCOPE["replay"]["BUILD_OPTIONS"], "--features", "localnet"])

    def test_a_skipped_test_is_left_out_by_name(self):
        self.suites["one"]["skip"] = {"needs_input": {"reason": "It needs a node.", "issue": 1}}
        with self.assertRaisesRegex(SystemExit, "1 suites failed or did not run: .'one'"):
            self.main("--group", "g")
        self.assertEqual(self.calls[0][1],
                         ["--include-ignored", "--exact", "--skip", "needs_input"])

    def test_a_group_names_existing_tests_and_runs_some(self):
        skipped = {"reason": "It needs a node.", "issue": 1}
        for change, message in (
                ({"only": ["renamed"]}, "one has no test .'renamed'."),
                ({"only": ["needs_input", "renamed"]}, "one has no test .'renamed'."),
                ({"skip": {"renamed": skipped}}, "one has no test .'renamed'."),
                ({"only": ["funded"]}, "one has no test .'funded'."),
                ({"skip": {"needs_input": skipped, "runs": skipped}}, "runs no test of one")):
            with self.subTest(change=change), \
                    patch.dict(self.suites, one={"group": "g", **change}), \
                    self.assertRaisesRegex(SystemExit, message):
                self.main("--group", "g")
        self.assertEqual(self.calls, [])

    def test_a_suite_in_two_groups_runs_the_named_tests_of_each(self):
        self.suites = {"one": [{"group": "g", "only": ["needs_input"],
                                "env": {"NOCTIUM_X": "given"}},
                               {"group": "other", "only": ["funded", "runs"],
                                "env": {"NOCTIUM_X": "node"}}]}
        self.outcomes = {"needs_input": "ok"}
        self.main("--group", "g")
        self.outcomes = {"funded": "ok", "runs": "ok"}
        self.main("--group", "other")
        self.assertEqual([(call[1][2:], call[4]) for call in self.calls],
                         [(["needs_input"], "given"), (["funded", "runs"], "node")])
        self.outcomes = {"funded": "ok"}
        with self.assertRaisesRegex(SystemExit, "1 suites failed"):
            self.main("--group", "other")

    def test_the_library_is_a_cargo_target_of_its_own(self):
        self.suites["--lib"] = self.suites.pop("one")
        self.sources["--lib"] = self.sources["one"]
        self.main("--group", "g")
        self.assertEqual({call[0]: call[3] for call in self.calls},
                         {"--lib": ["--lib"], "two": ["--test", "two"]})

    def test_every_expected_test_must_run_and_pass(self):
        for ok, outcomes in ((True, {"runs": "ok"}),
                             (True, {**self.outcomes, "needs_input": "ignored"}),
                             (True, {**self.outcomes, "extra": "ok"}), (False, self.outcomes)):
            with self.subTest(ok=ok, outcomes=outcomes), \
                    patch.object(self, "ok", ok), patch.object(self, "outcomes", outcomes), \
                    self.assertRaisesRegex(SystemExit, "2 suites failed"):
                self.main("--group", "g")

    def test_a_suite_that_executes_no_test_is_not_run(self):
        for ok, word in ((True, "NOT RUN"), (False, "FAILED")):
            with self.subTest(ok=ok), patch.object(self, "ok", ok), \
                    patch.object(self, "outcomes", {}):
                with self.assertRaisesRegex(SystemExit, "2 suites failed or did not run"):
                    self.main("--group", "g")
                self.assertIn(f"{word} one: 0 of 2 tests passed", self.output.getvalue())

    def test_missing_input_fails_the_suite(self):
        def value(*_):
            raise SCOPE["replay"]["ReplayError"]("missing pinned input K7_SRS")
        with patch.object(self, "fake_runner", lambda inventory, scratch, selected: SimpleNamespace(
                inventory=inventory, scratch=scratch, value=value)), \
                self.assertRaisesRegex(SystemExit, "2 suites failed"):
            self.main("--group", "g")

    def test_unknown_group_and_shards(self):
        with self.assertRaisesRegex(SystemExit, "no group absent"):
            self.main("--group", "absent")
        for shard in ("1/2", "2/2"):
            self.assertIn("2 of 4 checks in 1 test programs",
                          self.main("--group", "g", "--shard", shard))
        self.assertEqual(sorted(call[0] for call in self.calls), ["one", "two"])


if __name__ == "__main__":
    unittest.main()
