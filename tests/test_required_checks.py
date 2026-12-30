import contextlib
import io
from pathlib import Path
import re
import runpy
import shutil
import subprocess
import tempfile
import unittest

EVERY_PULL_REQUEST = True
ROOT = Path(__file__).resolve().parents[1]
CHECKS = runpy.run_path(str(ROOT / "scripts/required-checks.py"))
MARK = "EVERY_PULL_REQUEST = True\n"
CASE = ("import unittest\n\n{mark}\n\nclass Example(unittest.TestCase):\n    def test_one(self):\n"
        "        self.assertEqual({value}, 1)\n")
STEP = """      - name: {name}
        run: |
          [ "$GITHUB_EVENT_NAME" != pull_request ] || set -- --base HEAD^1
          python3 -B scripts/required-checks.py {job} "$@"
"""


class RequiredChecks(unittest.TestCase):
    def setUp(self):
        directory = tempfile.TemporaryDirectory()
        self.addCleanup(directory.cleanup)
        self.root = Path(directory.name) / "project"
        (self.root / "scripts").mkdir(parents=True)
        (self.root / "tests").mkdir()
        shutil.copy(ROOT / "scripts/run-python-tests.py", self.root / "scripts")
        for name in (*CHECKS["SCRIPTS"], "scripts/pending_evidence.py"):
            (self.root / name).write_text("import sys\nprint('ran', *sys.argv[1:])\n")
        self.test = self.root / "tests/test_page.py"
        self.test.write_text(CASE.format(mark=MARK, value=1))
        self.git("init", "-q", "-b", "next")
        self.commit()

    def git(self, *arguments):
        subprocess.run(["git", "-c", "user.name=T", "-c", "user.email=t@example.invalid", *arguments],
                       cwd=self.root, check=True, capture_output=True)

    def commit(self):
        self.git("add", "-A")
        self.git("commit", "-qm", "change", "--allow-empty")

    def outcome(self, jobs=("links", "pins"), base=None, root=None):
        with contextlib.redirect_stdout(io.StringIO()) as output:
            code = CHECKS["run"](root or self.root, list(jobs), base)
        return code, output.getvalue()

    def expect(self, code, text, **options):
        found, output = self.outcome(**options)
        self.assertEqual(found, code, output)
        self.assertIn(text, output)
        self.assertEqual("REQUIRED CHECKS GREEN" in output, not code and "jobs" not in options)

    def test_both_workflows_run_this_program_and_nothing_else(self):
        for file, job, title in (("links.yml", "links", "Relative links and anchors"),
                                 ("evidence-pins.yml", "pins", "Pinned files and open evidence")):
            text = (ROOT / ".github/workflows" / file).read_text()
            with self.subTest(file=file):
                self.assertEqual(re.findall(r"^    name: (.*)$", text, re.M), [title])
                name = re.search(r"^      - name: (.*)$", text, re.M)[1]
                self.assertTrue(text.endswith("          fetch-depth: 0\n" + STEP.format(name=name, job=job)))
                self.assertEqual(len(re.findall(r"^ +(?:- )?(?:run|uses):", text, re.M)), 2)

    def test_the_real_list_holds_the_page_tests(self):
        marked = CHECKS["marked_tests"]()
        self.assertLessEqual({"tests/test_reader_pages.py", "tests/test_markdown_links.py",
                              "tests/test_required_checks.py"}, set(marked))

    def test_everything_passes(self):
        self.expect(0, "PASS tests/test_page.py: 1 passed, 0 skipped", base="HEAD")
        self.expect(0, "PASS scripts/pending_evidence.py --base HEAD", base="HEAD")

    def test_a_marked_test_really_runs(self):
        self.test.write_text(CASE.format(mark=MARK, value=2))
        self.commit()
        self.expect(1, "FAIL tests/test_page.py failed")
        self.test.write_text(f"import unittest\n{MARK}")
        self.commit()
        self.expect(1, "FAIL tests/test_page.py has no tests")

    def test_a_failing_script_is_red(self):
        for name in (*CHECKS["SCRIPTS"], "scripts/pending_evidence.py"):
            text = (self.root / name).read_text()
            (self.root / name).write_text("raise SystemExit('the reason')\n")
            self.commit()
            with self.subTest(script=name):
                self.expect(1, f"FAIL {name}\nthe reason")
            (self.root / name).write_text(text)
            self.commit()

    def test_an_empty_list_is_refused(self):
        self.test.write_text(CASE.format(mark="", value=1))
        self.commit()
        self.expect(1, "FAIL no test file has the mark")

    def test_a_mark_in_another_form_is_refused(self):
        for mark in ("EVERY_PULL_REQUEST = 1\n", "EVERY_PULL_REQUEST: bool = True\n", MARK + MARK):
            (self.root / "tests/test_other.py").write_text(CASE.format(mark=mark, value=1))
            self.commit()
            with self.subTest(mark=mark):
                self.expect(1, "FAIL write the mark once, as EVERY_PULL_REQUEST = True: tests/test_other.py")

    def test_a_lost_mark_is_red_and_a_removed_file_is_not(self):
        (self.root / "tests/test_other.py").write_text(CASE.format(mark=MARK, value=1))
        self.commit()
        self.test.write_text(CASE.format(mark="", value=1))
        self.commit()
        self.expect(1, "FAIL tests/test_page.py lost its mark", base="HEAD^1")
        self.test.unlink()
        self.commit()
        self.expect(0, "PASS tests/test_other.py", base="HEAD~2")

    def test_what_did_not_run_is_named_and_not_green(self):
        self.expect(2, "NOT RUN pins: the base origin/next is missing", base="origin/next")
        self.git("branch", "ahead")
        self.git("checkout", "-q", "ahead")
        self.commit()
        self.git("checkout", "-q", "next")
        self.expect(2, "NOT RUN links: HEAD does not hold the newest ahead. Merge it first", base="ahead")
        (self.root / "new").write_text("")
        self.expect(2, "commit or remove these changes first:\n?? new")

    def test_a_shallow_copy_is_not_green(self):
        copy = self.root.parent / "copy"
        self.commit()
        subprocess.run(["git", "clone", "-q", "--depth", "1", f"file://{self.root}", str(copy)], check=True)
        self.expect(2, "the full history is missing. Run: git fetch --unshallow", root=copy)

    def test_one_job_alone_does_not_claim_both(self):
        self.expect(0, "NOT RUN pins: not asked for\nlinks passed", jobs=["links"])


if __name__ == "__main__":
    unittest.main()
