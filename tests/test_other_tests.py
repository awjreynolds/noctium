"""Check that the tests without a step of their own run, and that only a new failure is red."""
import contextlib
import io
import os
from pathlib import Path
import runpy
import shutil
import signal
import subprocess
import sys
import tempfile
import time
import unittest
from unittest.mock import patch

EVERY_PULL_REQUEST = True
ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
CHECK = runpy.run_path(str(ROOT / "scripts/run-other-tests.py"))
CASE = "import unittest\n\n\nclass A(unittest.TestCase):\n    def test_one(self):\n        self.assertEqual({one}, 1)\n\n    def test_two(self):\n        self.assertEqual({two}, 1)\n"
NODE = "import {{ test }} from 'node:test';\nimport assert from 'node:assert';\ntest('first', () => assert.equal({one}, 1));\ntest('second', () => assert.equal({two}, 1));\n"


class OtherTests(unittest.TestCase):
    def setUp(self):
        self.root = Path(self.enterContext(tempfile.TemporaryDirectory())) / "project"
        (self.root / "scripts").mkdir(parents=True)
        (self.root / "tests").mkdir()
        shutil.copy(ROOT / "scripts/run-python-tests.py", self.root / "scripts")
        self.git("init", "-q")
        self.prepared = []
        self.enterContext(patch.dict(CHECK["run"].__globals__, prepare=self.prepared.append))

    def git(self, *arguments):
        subprocess.run(["git", "-c", "user.name=T", "-c", "user.email=t@example.invalid", *arguments],
                       cwd=self.root, check=True, capture_output=True)

    def write(self, form, one, two):
        for name, text in (("tests/test_a.py", CASE), ("tests/a.test.mjs", NODE)):
            if name.endswith(form):
                (self.root / name).write_text(text.format(one=one, two=two))
        self.git("add", "-A")
        self.git("commit", "-qm", "change", "--allow-empty")

    def outcome(self, form, base="HEAD^"):
        name = "tests/test_a.py" if form == ".py" else "tests/a.test.mjs"
        with contextlib.redirect_stdout(io.StringIO()) as output:
            passed = CHECK["light"](self.root, [name], base)
        return passed, output.getvalue()

    def test_only_a_new_failure_is_red(self):
        for form in (".py", ".mjs"):
            for before, after, passed, text in (
                    ((2, 1), (1, 1), True, "PASS"), ((2, 1), (3, 1), True, "RED BEFORE"),
                    ((1, 1), (1, 2), False, "FAIL"), ((2, 1), (2, 2), False, "FAIL"), ((2, 1), (1, 2), False, "FAIL")):
                with self.subTest(form=form, before=before, after=after):
                    self.write(form, *before)
                    self.write(form, *after)
                    found, output = self.outcome(form)
                    self.assertEqual(found, passed, output)
                    self.assertIn(f"{text} tests/", output)
                    self.assertEqual("two" in output or "second" in output, not passed, output)

    def test_a_new_file_has_no_excuse(self):
        self.git("commit", "-qm", "empty", "--allow-empty")
        self.write(".py", 1, 2)
        self.assertEqual(self.outcome(".py")[0], False)

    def test_a_file_that_ends_early_is_red_unless_it_did_before(self):
        self.write(".py", 1, 1)
        (self.root / "tests/test_a.py").write_text("import os\nos._exit(3)\n")
        self.git("commit", "-qam", "change")
        found, output = self.outcome(".py")
        self.assertEqual((found, "ended before it reported a result" in output), (False, True), output)
        self.git("commit", "-qm", "again", "--allow-empty")
        self.assertTrue(self.outcome(".py")[0])

    def slow(self):
        """Return an expression that says when it runs and then never ends, and let that be the limit."""
        self.running = self.root.parent / "running"

        def limited(process):
            while process.poll() is None:
                if self.running.is_file():
                    self.running.unlink()
                    return None
                time.sleep(0.01)
            return process.returncode

        self.enterContext(patch.dict(CHECK["run"].__globals__, limited=limited))
        return f"[open({str(self.running)!r}, 'w').close(), __import__('time').sleep(600)]"

    def test_a_file_that_does_not_end_is_red(self):
        self.write(".py", 1, 1)
        self.write(".py", self.slow(), 1)
        found, output = self.outcome(".py")
        self.assertEqual((found, CHECK["UNFINISHED"] in output), (False, True), output)

    def test_the_limit_is_in_seconds(self):
        with patch.dict(CHECK["run"].__globals__, SECONDS=0.1):
            self.assertEqual(CHECK["finished"](["sleep", "600"], self.root)[0], None)
        self.assertEqual(CHECK["finished"](["sh", "-c", "exit 3"], self.root)[0], 3)

    def test_a_limit_on_one_side_of_a_red_file_is_no_new_failure(self):
        slow = self.slow()
        for before, after in (((2, 1), (slow, 1)), ((slow, 1), (2, 1)), ((slow, 1), (slow, 3))):
            self.write(".py", *before)
            self.write(".py", *after)
            found, output = self.outcome(".py")
            self.assertEqual((found, "RED BEFORE tests/test_a.py: not finished in time" in output), (True, True), output)

    def test_what_a_stopped_test_started_ends_too(self):
        slow, mark = self.slow(), self.root.parent / "mark"
        shell = f'echo $$ > "{mark}.new"; mv "{mark}.new" "{mark}"; exec sleep 600'
        (self.root / "tests/helper.py").write_text(
            "import os\nimport subprocess\nimport time\n\n\ndef start():\n"
            f"    subprocess.Popen(['sh', '-c', {shell!r}])\n    while not os.path.isfile({str(mark)!r}):\n        time.sleep(0.01)\n    return 1\n")
        for body in ("__import__('helper').start()", f"[__import__('helper').start(), {slow}]"):
            self.write(".py", body, 1)
            self.outcome(".py", None)
            child = int(mark.read_text())
            mark.unlink()
            self.assertTrue(self.gone(child), body)

    def gone(self, process):
        """Say whether a process ends without help. One that does not is stopped here."""
        for _ in range(500):
            try:
                os.kill(process, 0)
            except ProcessLookupError:
                return True
            time.sleep(0.01)
        os.kill(process, signal.SIGKILL)
        return False

    def test_without_a_base_every_failure_is_red(self):
        self.write(".py", 2, 1)
        self.write(".py", 3, 1)
        self.assertFalse(self.outcome(".py", None)[0])

    def test_both_trees_are_prepared_and_the_copy_is_removed(self):
        self.write(".py", 2, 1)
        self.write(".py", 3, 1)
        self.outcome(".py")
        self.assertEqual([self.root, "base"], [self.prepared[0], self.prepared[1].name])
        listed = subprocess.check_output(["git", "worktree", "list"], cwd=self.root, text=True)
        self.assertEqual(len(listed.splitlines()), 1)

    def test_a_file_that_needs_a_build_is_not_run_and_says_where_it_runs(self):
        self.write(".py", 1, 1)
        self.write(".py", 2, 1)
        with patch.dict(CHECK["NEEDS_BUILD"], {"tests/test_a.py": ""}):
            found, output = self.outcome(".py")
        self.assertEqual(found, True, output)
        self.assertIn("NOT RUN tests/test_a.py: needs a build. The suite tests-with-a-build of long-checks.yml runs it", output)

    def test_every_entry_uses_a_build_and_the_suite_runs_it(self):
        chosen = CHECK["chosen"]()
        for name, place in CHECK["NEEDS_BUILD"].items():
            self.assertIn(name, chosen)
            self.assertRegex((ROOT / (place or name)).read_text(), CHECK["USES_BUILD"], f"{name} needs no build any more")
            self.assertIn(place.removeprefix("examples/"), (ROOT / name).read_text())
        suites = runpy.run_path(str(ROOT / "scripts/long-checks.py"))["SUITES"]
        self.assertEqual(suites[CHECK["SUITE"]][-1], "python3 -B scripts/run-other-tests.py --built")

    def test_a_program_that_a_script_starts_is_no_test(self):
        self.write(".py", 1, 1)
        for line, started in (("", False), ("python3 -B tests/test_a.py report.json", True),
                              ('run([sys.executable, "tests/test_a.py", "x"])', True), ("# see tests/test_a.py", False)):
            (self.root / "tests/test_a.py").write_text("import argparse\n")
            (self.root / "scripts/replay.sh").write_text(line + "\n")
            self.git("add", "-A")
            self.git("commit", "-qm", "change", "--allow-empty")
            found, output = self.outcome(".py", None)
            self.assertEqual(found, started, output)
            self.assertIn("holds no test, scripts/replay.sh starts it with arguments" if started else "has no tests", output)

    def test_every_test_file_is_named_by_a_step_or_chosen(self):
        chosen = CHECK["chosen"]()
        self.assertEqual(len(chosen), len(set(chosen)))
        self.assertLessEqual({"tests/test_unrun_lean.py", "sdk/typescript/test/client.test.mjs"}, {*chosen})
        self.assertNotIn("tests/test_swift_rust_record.py", chosen)
        self.assertFalse({"tests/test_reader_pages.py", "tests/test_code_rules.py", "tests/test_impact.py",
                          "tests/test_factory_ci_scope.py", "scripts/preview/funding.test.mjs"} & {*chosen})
        with patch.object(CHECK["pull_request_steps"], "read", return_value=type("Reading", (), {"every": []})):
            everything = CHECK["chosen"]()
        self.assertLess({*chosen, "tests/test_reader_pages.py", "tests/test_impact.py"}, {*everything})


if __name__ == "__main__":
    unittest.main()
