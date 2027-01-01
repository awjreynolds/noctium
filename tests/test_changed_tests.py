import pathlib
import runpy
import shutil
import sys
import tempfile
import time
import unittest
from unittest.mock import patch

EVERY_PULL_REQUEST = True
ROOT = pathlib.Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
CHECK = runpy.run_path(str(ROOT / "scripts/required-checks.py"))
OTHERS = runpy.run_path(str(ROOT / CHECK["OTHERS"]))


class ChangedTests(unittest.TestCase):
    def setUp(self):
        self.root = pathlib.Path(self.enterContext(tempfile.TemporaryDirectory()))
        (self.root / "scripts").mkdir()
        shutil.copy(ROOT / "scripts/run-python-tests.py", self.root / "scripts")
        self.names = []

    def case(self, name, body):
        self.names.append(name)
        (self.root / name).write_text(f"import unittest\nclass Case(unittest.TestCase):\n    def test_one(self):\n        {body}\n")

    def run_changed(self, paths, seconds=90):
        with patch.dict(OTHERS, selection=lambda root: (self.names, [])):
            return CHECK["changed_tests"](self.root, OTHERS, paths, seconds)

    def test_changed_and_referenced_files_only(self):
        self.case("test_red.py", "self.fail('broken')")
        self.case("test_path.py", "print('runner.py')")
        self.case("test_import.py", "from scripts import (\n            helper,\n        )")
        self.case("test_unused.py", "print('other_runner.py')")
        (self.root / "scripts/helper.py").touch()
        (self.root / "test_routed.py").touch()
        results = self.run_changed(["test_red.py", "test_routed.py", "scripts/runner.py", "scripts/helper.py", "scripts/new.sh"])
        self.assertEqual([(state, label) for state, label, _ in results], [
            ("NOTE", "scripts/new.sh: no test names this script"),
            ("FAIL", "test_red.py"), ("PASS", "test_path.py"), ("PASS", "test_import.py")])
        self.assertIn("broken", results[1][2])

    def test_docs_need_no_selection(self):
        with patch.dict(OTHERS, selection=None):
            self.assertEqual(CHECK["changed_tests"](self.root, OTHERS, paths=["docs/page.md"]), [])

    def test_parallel_deadline_and_omissions(self):
        for index in range(4):
            self.case(f"test_{index}.py", "import time\n        time.sleep(10)")
        self.case("test_build.py", 'print(["lake", "build", "noctium"])')
        self.case("test_fast.py", "pass")
        for index in range(3):
            self.case(f"test_wait_{index}.py", "import time\n        time.sleep(10)")
        start = time.monotonic()
        results = self.run_changed(self.names, 1)
        self.assertLess(time.monotonic() - start, 2.5)
        self.assertEqual([state for state, _, _ in results], ["LEFT OUT"] * 5 + ["PASS"] + ["LEFT OUT"] * 3)
        for name, (_, label, _) in zip(self.names, results, strict=True):
            self.assertIn(name, label)
        self.assertIn("builds the whole library", results[4][1])
        self.assertIn("before start", results[-1][1])


if __name__ == "__main__":
    unittest.main()
