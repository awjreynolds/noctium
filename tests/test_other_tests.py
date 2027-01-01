"""Check that the tests without a step of their own run, and that only a new failure is red."""
import contextlib
import io
import json
import os
from pathlib import Path
import re
import runpy
import shutil
import signal
import subprocess
import sys
import tempfile
import time
from types import SimpleNamespace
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
            passed = CHECK["run"](self.root, [name], base)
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

    def test_a_file_name_with_an_accent_is_read_as_it_is(self):
        name = "tests/test_café.py"
        (self.root / name).write_text(CASE.format(one=1, two=1))
        self.write(".py", 1, 1)
        self.assertIn(name, CHECK["LISTER"]["tracked_files"](self.root))

    def test_a_file_without_a_passed_test_is_named(self):
        self.write(".mjs", 1, 1)
        path, runner = self.root / "tests/a.test.mjs", self.root / "scripts/run-python-tests.py"
        head = "import test from 'node:test';\n"
        for text, word in ((f"{head}test.skip('x', () => {{}});\n", "NOT RUN"), ("console.log('pass 7');\n", "NOT RUN"),
                           (f"{head}test.skip('x', () => {{}});\ntest('y', () => {{}});\n", "PASS")):
            with self.subTest(text):
                path.write_text(text)
                printed = self.outcome(".mjs", None)[1]
                self.assertIn(f"\n{word} tests/a.test.mjs", printed)
                self.assertIn(f"1 files: {int(word == 'PASS')} passed, ", printed)
                with contextlib.redirect_stdout(io.StringIO()) as output:
                    CHECK["run_built"](self.root, ["tests/a.test.mjs"], {})
                self.assertIn(f"\n{word} tests/a.test.mjs", output.getvalue())
        runner.write_text(runner.read_text().replace("NOT_RUN = {", 'NOT_RUN = {"tests/test_a.py": {"*": "no input"},'))
        self.write(".py", 1, 1)
        skipped = CASE.format(one=1, two=1).replace("class A", '@unittest.skip("no input")\nclass A')
        (self.root / "tests/test_a.py").write_text(skipped)
        self.assertIn("\nNOT RUN tests/test_a.py: no test passed", self.outcome(".py", None)[1])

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

        wait = CHECK["limited"]

        def limited(process, deadline=None):
            if deadline is not None:
                return wait(process, deadline)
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

    def test_a_file_that_ended_at_the_limit_runs_again_alone(self):
        slow, second = self.slow(), self.root.parent / "second"
        first = f"1 if __import__('os').path.exists({str(second)!r}) else [open({str(second)!r}, 'w').close(), {slow}]"
        self.write(".py", 1, 1)
        for one, passed, text in ((first, True, "PASS tests/test_a.py"), (slow, False, "FAIL tests/test_a.py")):
            self.write(".py", one, 1)
            found, output = self.outcome(".py", "HEAD~" + ("1" if passed else "2"))
            self.assertEqual((found, text in output), (passed, True), output)
            self.assertEqual(output.count("tests/test_a.py ended at the limit and runs again alone"), 1)
            self.assertEqual(output.count("1 files in"), 2 if passed else 3, output)

    def test_a_file_that_waits_for_a_build_at_the_limit_is_not_judged_and_runs_once(self):
        slow = self.slow()
        progress = "ℹ [12/987] Built Noctium.Base (1.2s)"
        job = [("ci:proofs", "python3 -B tests/test_a.py")]
        for text, jobs, judged in ((progress, job, False), ("build the compiler with `lake build` first", job, False),
                                   (progress, [], True), ("[12/987] Built Other.Base", job, True), ("", job, True)):
            suites = {"SUITES": {**CHECK["LISTER"]["SUITES"], "workflow_steps": lambda root, jobs=jobs: jobs}}
            with self.subTest(text=text, jobs=jobs), patch.dict(CHECK["LISTER"], suites):
                self.write(".py", 1, 1)
                self.write(".py", f"[print({text!r}, flush=True), {slow}]", 1)
                found, output = self.outcome(".py")
                self.assertEqual(found, not judged, output)
                self.assertEqual("NOT JUDGED tests/test_a.py: it ended at the limit while it waited for a build, "
                                 "ci:proofs runs it, not on a pull request" in output, not judged, output)
                self.assertEqual("FAIL tests/test_a.py" in output, judged, output)
                self.assertEqual(output.count("1 files in"), 3 if judged else 1, output)
                self.assertEqual("1 files: 0 passed, 1 red before or not judged, 0 broken here" in output, not judged, output)

    def test_a_test_that_needs_the_compiler_fails_at_once_and_builds_nothing(self):
        compiler = str(ROOT / "tests/compiler-core")
        self.enterContext(patch.object(sys, "path", [compiler, *sys.path]))
        editor = runpy.run_path(f"{compiler}/test_editor.py")
        opened = []
        server = editor["LanguageServer"].__new__(editor["LanguageServer"])
        server.send = lambda **message: opened.append(message)
        server.wait_for, server.unfinished = lambda request: [], lambda notices, uri: False
        server.diagnostics(self.root / "scripts/run-python-tests.py")
        self.assertEqual(opened[0]["params"]["dependencyBuildMode"], "never")
        reported = lambda *parts: [{"method": "$/lean/fileProgress", "params": {
            "textDocument": {"uri": "a"}, "processing": [{"kind": kind} for kind in parts]}}]
        del server.unfinished
        for parts, waits in (((), False), ((2,), False), ((1,), True), ((2, 1), True)):
            self.assertEqual(server.unfinished(reported(*parts), "a"), waits, parts)
        guide = runpy.run_path(str(ROOT / "tests/test_guide_examples.py"))["TokenGuide"]("test_walkthrough")
        names = guide.test_walkthrough.__globals__
        started = []
        with (patch.dict(names, NOCTIUM=self.root / "no-compiler"), patch.dict(os.environ),
              patch.object(names["subprocess"], "run", lambda *command, **_: started.append(command))):
            os.environ.pop("NOCTIUM_RELEASE", None)
            os.environ.pop("NOCTIUM_TRIAL", None)
            with self.assertRaisesRegex(RuntimeError, CHECK["UNBUILT"]):
                guide.test_walkthrough()
        self.assertEqual(started, [])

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

    def test_a_file_that_builds_the_library_is_not_run_and_named_with_its_job(self):
        self.write(".py", 1, 1)
        slow = 'subprocess.run(["lake", "build", "noctium"])\nraise SystemExit(3)\n'
        jobs = {"SUITES": {**CHECK["LISTER"]["SUITES"], "workflow_steps": lambda root: [("ci:proofs", "python3 -B tests/test_a.py"), ("ci:x", "true")]}}
        with patch.dict(CHECK["LISTER"], jobs):
            (self.root / "tests/test_a.py").write_text(slow)
            self.git("commit", "-qam", "change")
            found, output = self.outcome(".py")
            self.assertEqual(found, True, output)
            self.assertIn("NOT RUN tests/test_a.py: builds the whole library itself, ci:proofs runs it, not on a pull request", output)
            self.assertIn("0 files: 0 passed", output)
            (self.root / "tests/test_a.py").write_text(slow.replace('"])', '"], cwd=self.root)'))
            self.git("commit", "-qam", "change")
            self.assertNotIn("NOT RUN", self.outcome(".py")[1])

    def test_a_program_that_a_script_starts_is_no_test(self):
        self.write(".py", 1, 1)
        (self.root / "tests/test_a.py").write_text("import argparse\n")
        self.git("commit", "-qam", "change")
        found, output = self.outcome(".py")
        self.assertEqual((found, "has no tests" in output), (False, True), output)
        for line in ("python3 -B tests/test_a.py report.json", 'run([sys.executable, "tests/test_a.py", "x"])'):
            (self.root / "scripts/replay.sh").write_text(line + "\n")
            self.git("add", "-A")
            self.git("commit", "-qm", "change")
            found, output = self.outcome(".py")
            self.assertEqual(found, True, output)
            self.assertIn("NOT RUN tests/test_a.py: holds no test, scripts/replay.sh starts it with arguments", output)
        (self.root / "scripts/replay.sh").write_text("# see tests/test_a.py\n")
        self.git("commit", "-qam", "change")
        self.assertNotIn("NOT RUN", self.outcome(".py")[1])

    def test_a_file_without_its_build_says_so(self):
        for text in ("object file '/a/.lake/build/lib/lean/A.olean' of module A does not exist",
                     "- '/a/.lake/build/lib/lean/A.olean' \n-  'of module A does not exist",
                     "A.lean:1:0: error: unknown module prefix 'Noctium'",
                     "No such file or directory: PosixPath('/a/.lake/build/bin/noctium')", "Cannot find module '/a/build/b/app.mjs' imported from /c"):
            self.assertRegex(text, CHECK["UNBUILT"])
        for text in ("No such file or directory: '/a/build/experiments/x'", "Cannot find module '/a/scripts/b.mjs'", "module A does not exist", "unknown module prefix 'Other'"):
            self.assertNotRegex(text, CHECK["UNBUILT"])
        broken = "exec('raise ValueError(\"object file \\'/a/.lake/build/A.olean\\' of module A does not exist\")')"
        for number in (1, 2):
            self.write(".py", f"[{number}, {broken}]", 1)
        with patch.dict(CHECK["LISTER"], {"SUITES": {**CHECK["LISTER"]["SUITES"], "workflow_steps": lambda root: []}}):
            found, output = self.outcome(".py")
        self.assertEqual(found, True, output)
        self.assertIn("RED BEFORE tests/test_a.py: 1 failures, none is new, needs a build, no job runs it", output)

    def test_a_new_test_without_its_build_is_not_judged_and_an_old_one_is(self):
        missing = "object file '/a/.lake/build/A.olean' of module A does not exist"
        added = {".py": "\n    def test_three(self):\n        self.fail()\n", ".mjs": "test('third', () => assert.fail());\n"}
        broken = {".py": f'self.fail("{missing}")', ".mjs": f'assert.fail("{missing}")'}
        jobs = {"SUITES": {**CHECK["LISTER"]["SUITES"], "workflow_steps": lambda root: [("ci:proofs", "python3 -B tests/test_a.py"), ("ci:proofs", "node tests/a.test.mjs")]}}
        for form, more in added.items():
            name, new, old = ("tests/test_a.py", "test_three", "test_two") if form == ".py" else ("tests/a.test.mjs", "third", "second")
            lacks = broken[form]
            for before, one, two, judged in ((lacks, lacks, 1, False), (lacks, lacks, 2, False), (2, lacks, 1, True), (lacks, 2, 1, True)):
                with self.subTest(form=form, before=before, one=one, two=two), patch.dict(CHECK["LISTER"], jobs):
                    self.write(form, before, 1)
                    self.write(form, one, two)
                    (self.root / name).write_text((self.root / name).read_text() + more)
                    self.git("commit", "-qam", "change")
                    found, output = self.outcome(form, "HEAD^^")
                    self.assertEqual(found, two == 1 and not judged, output)
                    before_it, _, failed = output.partition(f"FAIL {name}")
                    lines = [line for line in before_it.splitlines() if line.startswith("NOT JUDGED")]
                    self.assertEqual(len(lines), not judged, output)
                    self.assertTrue(all(line.startswith(f"NOT JUDGED {name}: {new}") and line.endswith("ci:proofs runs it, not on a pull request")
                                        for line in lines), output)
                    named = failed.partition("Traceback")[0].partition("TAP version")[0]
                    self.assertEqual((old in named, new in named), (two == 2, judged), output)

    def test_a_new_file_without_its_build_is_not_judged_when_a_job_runs_it(self):
        self.git("commit", "-qm", "empty", "--allow-empty")
        lacks = "self.fail(\"object file '/a/.lake/build/lib/lean/A.olean' of module A does not exist\")"
        job = [("ci:proofs", "python3 -B tests/test_a.py")]
        for one, jobs, passed, text in (
                (lacks, job, True, "NOT JUDGED tests/test_a.py: the file is new and needs a build, ci:proofs runs it, not on a pull request"),
                (lacks, [], False, "NO JOB tests/test_a.py: the file is new and needs a build, no job runs it"),
                (2, job, False, "FAIL tests/test_a.py")):
            self.write(".py", one, "self.fail('noctium: command not found')")
            with patch.dict(CHECK["LISTER"], {"SUITES": {**CHECK["LISTER"]["SUITES"], "workflow_steps": lambda root, jobs=jobs: jobs}}):
                found, output = self.outcome(".py")
            self.assertEqual((found, text in output), (passed, True), output)
            self.assertEqual("FAIL tests/test_a.py" in output, not passed, output)
            self.git("rm", "-q", "tests/test_a.py")
            self.git("commit", "-qm", "gone")
            (self.root / "tests").mkdir(exist_ok=True)

    def test_only_a_name_that_the_file_spells_out_can_be_new(self):
        self.write(".mjs", 1, 1)
        self.write(".py", 1, 1)
        judge = CHECK["not_judged"]
        self.assertEqual(judge(self.root, "HEAD", "tests/a.test.mjs", {"first", "made 1", CHECK["WHOLE"]}), set())
        for name, text in (("tests/test_a.py", "\n    def setUpClass(cls):\n        pass\n\n    def test_new(self):\n        pass\n"),
                           ("tests/a.test.mjs", "test('new', () => {});\nfor (const i of [1]) test(`made ${i}`, () => {});\n")):
            (self.root / name).write_text((self.root / name).read_text() + text)
        self.assertEqual(judge(self.root, "HEAD", "tests/a.test.mjs", {"first", "made 1", "new"}), {"new"})
        python = {f"{name} (tests.test_a.A.{name})" for name in ("setUpClass", "test_one", "test_inherited", "test_new")}
        self.assertEqual(judge(self.root, "HEAD", "tests/test_a.py", python), {"test_new (tests.test_a.A.test_new)"})

    def test_what_a_stopped_test_started_ends_too(self):
        slow, mark = self.slow(), self.root.parent / "mark"
        shell = f'echo $$ > "{mark}.new"; mv "{mark}.new" "{mark}"; exec sleep 600'
        (self.root / "tests/helper.py").write_text(
            "import os\nimport subprocess\nimport time\n\n\ndef start(apart=False):\n"
            f"    subprocess.Popen(['sh', '-c', {shell!r}], start_new_session=apart)\n    while not os.path.isfile({str(mark)!r}):\n        time.sleep(0.01)\n    return 1\n")
        stays, apart = "__import__('helper').start()", "__import__('helper').start(True)"
        for body in (stays, f"[{stays}, {slow}]", f"[{apart}, {slow}]"):
            self.write(".py", body, 1)
            self.outcome(".py", None)
            child = int(mark.read_text())
            mark.unlink()
            self.assertTrue(self.gone(child), body)

    def test_a_stopped_test_removes_its_temporary_folder(self):
        folder = "self.enterContext(__import__('tempfile').TemporaryDirectory(dir='.', prefix='left-'))"
        self.write(".py", f"[{folder}, {self.slow()}]", 1)
        found, output = self.outcome(".py", None)
        self.assertEqual((found, CHECK["UNFINISHED"] in output), (False, True), output)
        self.assertEqual(list(self.root.glob("left-*")), [])

    def test_a_build_line_printed_while_cleaning_up_excuses_nothing(self):
        late = "__import__('atexit').register(print, '[12/987] Built Noctium.Base', flush=True)"
        suites = {**CHECK["LISTER"]["SUITES"], "workflow_steps": lambda root: [("ci:proofs", "python3 -B tests/test_a.py")]}
        self.write(".py", 1, 1)
        self.write(".py", 2, f"[{late}, {self.slow()}]")
        with patch.dict(CHECK["LISTER"], SUITES=suites):
            found, output = self.outcome(".py")
        self.assertEqual((found, "FAIL tests/test_a.py" in output), (False, True), output)
        self.assertNotIn("NOT JUDGED", output)

    def test_a_process_started_while_cleaning_up_ends_too(self):
        ready, child = self.root / "ready", self.root / "child"
        (self.root / "stop.py").write_text(
            "import signal\nimport subprocess\nimport time\nfrom pathlib import Path\n\n\ndef start(*_):\n"
            "    started = subprocess.Popen(['sleep', '60'], start_new_session=True)\n"
            f"    Path({str(child)!r}).write_text(str(started.pid))\n    time.sleep(60)\n\n\n"
            f"signal.signal(signal.SIGTERM, start)\nPath({str(ready)!r}).touch()\ntime.sleep(60)\n")
        with patch.dict(CHECK["run"].__globals__, SECONDS=1, CLEANUP_SECONDS=1):
            self.assertIsNone(CHECK["finished"]([sys.executable, "-B", "stop.py"], self.root)[0])
        self.assertTrue(ready.exists())
        self.assertTrue(self.gone(int(child.read_text())))

    def test_a_process_that_ignores_the_first_signal_ends_too(self):
        ready, survived = self.root / "ready", self.root / "survived"
        command = ["sh", "-c", f"trap '' TERM; touch {ready}; for _ in $(seq 50); do sleep 0.1; done; touch {survived}"]
        with patch.dict(CHECK["run"].__globals__, SECONDS=1, CLEANUP_SECONDS=0.2):
            self.assertIsNone(CHECK["finished"](command, self.root)[0])
        self.assertEqual((ready.exists(), survived.exists()), (True, False))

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

    def test_after_a_build_only_a_known_file_may_be_red_and_only_while_it_is(self):
        for one, known, passed, text in ((1, {}, True, "PASS tests/test_a.py"), (2, {}, False, "FAIL tests/test_a.py"),
                                         (2, {"tests/test_a.py": "old"}, True, "KNOWN RED tests/test_a.py: old"),
                                         (1, {"tests/test_a.py": "old"}, False, "it is green. Take it off"),
                                         (1, {"tests/test_gone.py": "old"}, False, "no test file of this run")):
            self.write(".py", one, 1)
            with contextlib.redirect_stdout(io.StringIO()) as output:
                found = CHECK["run_built"](self.root, ["tests/test_a.py"], known)
            self.assertEqual((found, text in output.getvalue()), (passed, True), output.getvalue())

    def built(self, root, one, known):
        self.write(".py", one, 1)
        with contextlib.redirect_stdout(io.StringIO()) as output:
            passed = CHECK["run_built"](root, ["tests/test_a.py"], known)
        return passed, output.getvalue()

    def test_after_a_build_a_missing_build_is_named_as_a_gap_of_the_preparation(self):
        for text, lacks in (
                ("object file '/a/.lake/build/lib/lean/A.olean' of module A does not exist",
                 "/.lake/build/lib/lean/A.olean' of module A does not exist"),
                ("No such file or directory: '/a/runtime/target/debug/noctium-replay'", "/a/runtime/target/debug/noctium-replay"),
                ("spawnSync /a/.lake/build/bin/noctium ENOENT", "spawnSync /a/.lake/build/bin/noctium ENOENT"),
                ("ENOENT: no such file or directory, open '/a/runtime/target/debug/x'", "open '/a/runtime/target/debug/x"),
                ("missing bls_midnight_2p12 (393478 bytes), run curl -fL", "missing bls_midnight_2p12 (393478 bytes), run curl")):
            for known in ({}, {"tests/test_a.py": "old"}):
                with self.subTest(text=text, known=known):
                    passed, output = self.built(self.root, f"self.fail({text!r})", known)
                    self.assertFalse(passed)
                    self.assertIn("NOT PREPARED tests/test_a.py: the preparation is not complete\n", output)
                    self.assertRegex(output, rf"(?m)^  .*{re.escape(lacks)}$")
                    self.assertNotIn("FAIL tests/", output)
                    self.assertIn("0 wrong, 1 not prepared", output)

    def test_only_a_commit_that_a_shallow_clone_left_out_is_a_gap_of_the_preparation(self):
        self.write(".py", 1, 1)
        old = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=self.root, text=True).strip()
        reads = "__import__('subprocess').run(['git', 'ls-tree', {!r}], check=True, capture_output=True)"
        self.write(".py", reads.format(old), 1)
        shallow = self.root.parent / "shallow"
        subprocess.run(["git", "clone", "-q", "--depth", "1", self.root.as_uri(), str(shallow)], check=True)
        for root, commit, gap in ((shallow, old, True), (shallow, "f" * 40, True), (self.root, "f" * 40, False)):
            with self.subTest(root=root.name, commit=commit):
                (root / "tests/test_a.py").write_text(CASE.format(one=reads.format(commit), two=1))
                with contextlib.redirect_stdout(io.StringIO()) as output:
                    self.assertFalse(CHECK["run_built"](root, ["tests/test_a.py"], {}))
                self.assertEqual(f"commit {commit} is not in this shallow clone" in output.getvalue(), gap, output.getvalue())
                self.assertEqual("FAIL tests/test_a.py" in output.getvalue(), not gap)
        head = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=shallow, text=True).strip()
        self.assertEqual(CHECK["unprepared"](shallow, f"fatal: path 'gone' does not exist in '{head}'"), [])
        self.assertEqual(CHECK["unprepared"](shallow, f"AssertionError: '{old}' != '{'e' * 40}'"), [])

    def test_an_entry_excuses_only_while_its_step_is_open(self):
        (self.root / "docs/compatibility").mkdir(parents=True)
        (self.root / CHECK["OPEN"]).write_text(json.dumps({"pending": [{"step": "R1"}]}))
        (self.root / CHECK["KNOWN"]).write_text(json.dumps({
            "a": {"step": "R1", "reason": "old"}, "tests/test_a.py": {"step": "R2", "reason": "old"},
            "d": {"reason": "none"}}))
        self.assertEqual(CHECK["excused"](self.root), ({"a": "R1 old", "d": "none"}, {"tests/test_a.py"}))
        for one, text in ((2, "its step is closed. Repair it"), (1, "its step is closed. Take it off")):
            self.write(".py", one, 1)
            with contextlib.redirect_stdout(io.StringIO()) as output:
                found = CHECK["run_built"](self.root, ["tests/test_a.py"], {}, {"tests/test_a.py"})
            self.assertEqual((found, text in output.getvalue()), (False, True), output.getvalue())

    def test_the_red_list_can_only_shrink(self):
        known = self.root / CHECK["KNOWN"]
        self.write(".py", 1, 1)
        for text, added in (({"a": "x", "b": "x"}, []), ({"a": "y"}, []), ({"a": "y", "c": "x"}, ["c"])):
            known.write_text(json.dumps(text))
            self.git("add", "-A")
            self.git("commit", "-qm", "list")
            self.assertEqual(CHECK["grown"](self.root, "HEAD^"), added)
        listed = json.loads((ROOT / CHECK["KNOWN"]).read_text())
        for name, entry in listed.items():
            self.assertLessEqual({"reason"}, entry.keys(), name)
            self.assertLessEqual(entry.keys(), {"reason", "step", "tests"}, name)
            for test in entry.get("tests", []):
                self.assertRegex((ROOT / name).read_text(), rf"(?m)^    def {re.escape(test.rpartition('.')[2])}\(", name)
        self.assertEqual(CHECK["excused"](ROOT)[1], set(), "the step of these files is closed: they must be green and leave the list")
        self.assertLessEqual(listed.keys(), {*CHECK["chosen"]()})
        self.assertEqual(runpy.run_path(str(ROOT / "scripts/long-checks.py"))["SUITES"]["all-tests"][-1],
                         "python3 -B scripts/run-other-tests.py --built")

    def test_a_new_entry_needs_its_line_in_a_commit(self):
        name, line = "tests/test_a.py", "Known-red: tests/test_a.py A.test_one R1"
        entry = {"step": "R1", "reason": "x", "tests": ["A.test_one"]}
        whole = {"step": "R1", "reason": "x"}
        both = entry | {"tests": ["A.test_one", "A.test_two"]}
        for before, after, message, added in (
                ({}, entry, line, []), ({}, entry, "list", [name]), ({}, entry, f"list\n\n  {line}", [name]),
                ({}, entry, line.replace("test_one", "test_two"), [name]), ({}, entry, line.replace("R1", "R2"), [name]),
                ({}, entry, line.replace("test_a.py", "test_b.py"), [name]), ({}, both, line, [name]),
                ({}, both, f"{line}\n{line.replace('one', 'two')}", []), ({}, whole, line, [name]),
                ({}, entry | {"tests": []}, line, [name]), ({name: entry}, whole, line, [name]),
                ({name: entry}, both, "list", [name]), ({name: whole}, entry, "list", []), ({name: entry}, entry, "list", [])):
            with self.subTest(before=before, after=after, message=message):
                (self.root / CHECK["KNOWN"]).write_text(json.dumps(before))
                self.git("add", "-A")
                self.git("commit", "-qm", "before", "--allow-empty")
                (self.root / CHECK["KNOWN"]).write_text(json.dumps({name: after}))
                self.git("add", "-A")
                self.git("commit", "-qm", message, "--allow-empty")
                self.assertEqual(CHECK["grown"](self.root, "HEAD^"), added)

    def test_an_entry_with_named_tests_excuses_no_other_failure(self):
        name, named = "tests/test_a.py", {"tests/test_a.py": ["A.test_one"]}
        for one, two, passed, built, text in ((2, 1, True, True, f"KNOWN RED {name}: "), (2, 2, False, False, f"FAIL {name}\n  test_two"),
                                              (1, 2, False, False, f"FAIL {name}\n  test_two"), (1, 1, True, False, f"PASS {name}")):
            with self.subTest(one=one, two=two):
                self.write(".py", 1, 1)
                self.write(".py", one, two)
                with contextlib.redirect_stdout(io.StringIO()) as output:
                    found = CHECK["run"](self.root, [name], "HEAD^", named)
                self.assertEqual((found, text in output.getvalue()), (passed, True), output.getvalue())
                with contextlib.redirect_stdout(io.StringIO()) as output:
                    found = CHECK["run_built"](self.root, [name], {name: "old"}, named=named)
                self.assertEqual(found, built, output.getvalue())
        self.write(".py", 2, 1)
        both = {name: ["A.test_one", "A.test_two"]}
        with contextlib.redirect_stdout(io.StringIO()) as output:
            self.assertFalse(CHECK["run_built"](self.root, [name], {name: "old"}, named=both))
        self.assertIn("A.test_two is green. Take it off", output.getvalue())

    def test_a_named_test_of_one_class_excuses_no_other_class(self):
        same, other = "test_one (tests.test_a.A.test_one)", "test_one (tests.test_a.BA.test_one)"
        self.assertEqual(CHECK["beyond"]({same, other, "first"}, ["A.test_one", "first"]), {other})

    def test_only_an_open_step_gives_named_tests(self):
        (self.root / "docs/compatibility").mkdir(parents=True)
        (self.root / CHECK["OPEN"]).write_text(json.dumps({"pending": [{"step": "R1"}]}))
        (self.root / CHECK["KNOWN"]).write_text(json.dumps({
            "a": {"step": "R1", "reason": "x", "tests": ["A.b"]}, "b": {"step": "R2", "reason": "x", "tests": ["A.b"]},
            "c": {"step": "R1", "reason": "x"}}))
        self.assertEqual(CHECK["named_tests"](self.root), {"a": ["A.b"]})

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

    def test_a_copy_that_cannot_be_removed_leaves_the_comparison(self):
        self.write(".py", 2, 1)
        self.write(".py", 3, 1)
        for freed in (True, False):
            stuck = []

            def prepare(tree):
                if tree != self.root:
                    stuck.append(tree / "stuck")
                    stuck[0].mkdir()
                    (stuck[0] / "file").write_text("")
                    stuck[0].chmod(0o500)

            def pause(_):
                if freed:
                    stuck[0].chmod(0o700)

            clock = SimpleNamespace(sleep=pause, monotonic=time.monotonic)
            with self.subTest(freed=freed), patch.dict(CHECK["run"].__globals__, prepare=prepare, time=clock):
                passed, output = self.outcome(".py")
                folder = stuck[0].parents[1]
                if not freed:
                    self.addCleanup(shutil.rmtree, folder)
                    self.addCleanup(stuck[0].chmod, 0o700)
                self.assertTrue(passed, output)
                self.assertIn("RED BEFORE tests/test_a.py", output)
                self.assertEqual(f"LEFT BEHIND {folder}" in output, not freed, output)
                self.assertEqual(folder.exists(), not freed)
                listed = subprocess.check_output(["git", "worktree", "list"], cwd=self.root, text=True)
                self.assertEqual(len(listed.splitlines()), 1)

    def test_a_base_that_cannot_be_prepared_stays_an_error(self):
        self.write(".py", 2, 1)

        def prepare(tree):
            if tree != self.root:
                raise ValueError("not prepared")

        with patch.dict(CHECK["run"].__globals__, prepare=prepare), self.assertRaisesRegex(ValueError, "not prepared"):
            self.outcome(".py", "HEAD")
        with self.assertRaisesRegex(subprocess.CalledProcessError, "'worktree', 'add'"):
            CHECK["on_base"](self.root, "no-such-revision", [])

    def test_node_imports_need_a_runner_even_without_the_test_suffix(self):
        for name, source in (("zz.mjs", "import {test} from 'node:test'"),
                             ("suite.cjs", 'const test = require("node:test")'),
                             ("suite.ts", 'import test from "node:test"'),
                             ("dynamic.js", "await import('node:test')")):
            with self.subTest(name=name):
                path = self.root / "tests" / name
                path.write_text(source)
                imports = CHECK["node_imports"](self.root, [f"tests/{name}"], set())
                with self.assertRaisesRegex(ValueError, re.escape(f"tests/{name}")):
                    CHECK["check_node_routes"](imports, set())
                CHECK["check_node_routes"](imports, {f"tests/{name}"})

    def test_only_node_commands_in_reached_suites_count(self):
        name = "tests/helper.mjs"
        script = self.root / "scripts/hosts.sh"
        script.write_text(f"# node {name}\necho {name}\nnode --test tests/first.mjs # {name}\n")
        suites = {"all-tests": ["bash scripts/hosts.sh"]}
        self.assertNotIn(name, CHECK["suite_nodes"](self.root, suites))
        script.write_text(f"node --test tests/first.mjs {name}\n")
        self.assertNotIn(name, CHECK["suite_nodes"](self.root, {}))
        self.assertIn(name, CHECK["suite_nodes"](self.root, suites))

    def test_removing_a_suite_command_leaves_an_unrouted_import(self):
        with self.assertRaisesRegex(ValueError, "sdk/typescript/test/transaction-host.mjs"):
            CHECK["check_node_routes"](CHECK["selection"]()[1], set())

    def test_all_tests_runs_the_transaction_host(self):
        suites = runpy.run_path(str(ROOT / "scripts/long-checks.py"))["SUITES"]
        self.assertIn("sdk/typescript/test/transaction-host.mjs",
                      CHECK["suite_nodes"](ROOT, {"all-tests": suites["all-tests"]}))

    def shell_project(self):
        (self.root / ".github/workflows").mkdir(parents=True)
        (self.root / ".github/workflows/ci.yml").write_text(
            "on:\n  pull_request:\njobs:\n  quick:\n    runs-on: ubuntu-24.04\n    steps:\n"
            "      - run: true\n  hand:\n    if: github.event_name == 'workflow_dispatch'\n"
            "    runs-on: ubuntu-24.04\n    steps:\n      - run: bash tests/zz.sh\n")
        (self.root / "tests/zz.sh").write_text("bash tests/zz.sh\n")
        self.git("add", "-A")

    def routes(self, *commands, listed=()):
        CHECK["check_shell_routes"](self.root, {"all-tests": commands}, dict.fromkeys(listed, "reason"))

    def test_a_shell_test_without_a_caller_is_refused_by_name(self):
        self.shell_project()
        for command in ("true", "echo tests/zz.sh", "bash -n tests/zz.sh", "bash -en tests/zz.sh",
                        "bash -ne tests/zz.sh", "bash -u -en tests/zz.sh", "bash -eno pipefail tests/zz.sh",
                        "bash -o noexec tests/zz.sh", "true # or; bash tests/zz.sh", "true # see $(bash tests/zz.sh)",
                        "echo 'example; bash tests/zz.sh'",
                        "echo 'cd $(git rev-parse --show-toplevel) && bash tests/zz.sh'",
                        'echo "example; bash tests/zz.sh"',
                        "printf '%s' 'one\nbash tests/zz.sh\n'"):
            with self.subTest(command=command), self.assertRaisesRegex(ValueError, "No caller.*tests/zz.sh"):
                self.routes(command)
        self.routes(listed=["tests/zz.sh"])

    def test_a_pull_request_step_a_suite_or_a_script_behind_it_calls_a_shell_test(self):
        self.shell_project()
        (self.root / "scripts/outer.sh").write_text("if true; then\n  bash -e \"$root/tests/zz.sh\" one\nfi\n")
        self.git("add", "-A")
        for command in ("bash tests/zz.sh", "env true && ./tests/zz.sh", "bash scripts/outer.sh",
                        "bash -euo pipefail tests/zz.sh", "bash --norc tests/zz.sh", "bash 'tests/zz.sh'",
                        "echo 'one'; bash tests/zz.sh", "bash -c 'true; bash tests/zz.sh'"):
            with self.subTest(command=command):
                self.routes(command)
        self.shell_project_step("bash tests/zz.sh")
        self.routes()

    def shell_project_step(self, step):
        path = self.root / ".github/workflows/ci.yml"
        path.write_text(path.read_text().replace("run: true", f"run: {step}"))

    def test_the_shell_list_holds_no_called_or_missing_file(self):
        self.shell_project()
        for command, listed in (("bash tests/zz.sh", ["tests/zz.sh"]), ("true", ["tests/zz.sh", "tests/gone.sh"])):
            with self.subTest(listed=listed), self.assertRaisesRegex(ValueError, f"Take these off.*: {listed[-1]}$"):
                self.routes(command, listed=listed)

    def test_every_shell_test_has_a_caller_or_a_reason(self):
        listed = json.loads((ROOT / CHECK["UNCALLED"]).read_text())
        self.assertTrue(all(isinstance(reason, str) and reason.strip() for reason in listed.values()))
        suites = runpy.run_path(str(ROOT / "scripts/long-checks.py"))["SUITES"]
        CHECK["check_shell_routes"](ROOT, suites, listed)

    def test_no_reason_asks_for_an_archive_that_the_script_makes_or_does_not_use(self):
        listed = json.loads((ROOT / CHECK["UNCALLED"]).read_text())
        wrong = [name for name, reason in listed.items() if "SDK archive" in reason
                 and re.search(r"pack\.mjs|ln -s \S*/sdk/typescript", (ROOT / name).read_text())]
        self.assertEqual(wrong, [])

    def test_every_test_file_is_named_by_a_step_or_chosen(self):
        chosen, specialized = CHECK["selection"]()
        suites = runpy.run_path(str(ROOT / "scripts/long-checks.py"))["SUITES"]
        CHECK["check_node_routes"](specialized, CHECK["suite_nodes"](ROOT, suites))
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
