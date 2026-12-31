"""Check that the Python test runner refuses files that test nothing."""
import contextlib
import io
from pathlib import Path
import runpy
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
RUNNER = runpy.run_path(str(ROOT / "scripts/run-python-tests.py"))
HEAD = "import helper\nimport sys\nimport unittest\n\n\nclass Example(unittest.TestCase):\n"
PASSES = "    def test_passes(self):\n        self.assertEqual(helper.VALUE, 1)\n"
FAILS = "    def test_fails(self):\n        self.fail('expected')\n"
SKIPS = "    @unittest.skip('no input')\n    def test_skips(self):\n        pass\n"
CLASS_SKIPS = ("    @classmethod\n    def setUpClass(cls):\n"
               "        raise unittest.SkipTest('no input')\n\n")


class RunPythonTests(unittest.TestCase):
    def setUp(self):
        directory = tempfile.TemporaryDirectory()
        self.addCleanup(directory.cleanup)
        self.folder = Path(directory.name)
        (self.folder / "helper.py").write_text("VALUE = 1\n")

    def problems(self, text, reasons=None, named=True):
        path = self.folder / "test_example.py"
        path.write_text(text)
        self.output = io.StringIO()
        with contextlib.redirect_stdout(self.output):
            return RUNNER["check"]([str(path)] if named else [],
                                   {str(path): reasons} if reasons else {})

    def assert_problem(self, expected, *arguments, **options):
        found = self.problems(*arguments, **options)
        self.assertEqual(len(found), 1, found)
        self.assertIn(expected, found[0])

    def test_file_without_a_main_block_runs(self):
        self.assertEqual(self.problems(HEAD + PASSES + SKIPS), [])
        self.assertIn("1 passed, 1 skipped", self.output.getvalue())

    def test_file_that_loads_no_test_fails(self):
        self.assert_problem("has no tests", HEAD + "    pass\n")
        self.assert_problem("has no tests", "def test_plain():\n    pass\n")

    def test_failure_and_import_error_fail(self):
        self.assert_problem("failed", HEAD + PASSES + FAILS)
        self.assertIn("expected", self.output.getvalue())
        self.assert_problem("failed", "import absent_module\n" + HEAD + PASSES)

    def test_process_that_ends_early_fails(self):
        leave = "    def test_leaves(self):\n        import os\n        os._exit(0)\n"
        self.assert_problem("ended before", HEAD + PASSES + leave)

    def test_file_that_skips_every_test_needs_a_reason(self):
        for body in (SKIPS, CLASS_SKIPS + PASSES):
            with self.subTest(body=body):
                self.assert_problem("skipped every test", HEAD + body)
                self.assertEqual(self.problems(HEAD + body, {"*": "No input."}), [])
                self.assertIn("not run: *. No input.", self.output.getvalue())

    def test_listed_file_is_checked_without_being_named(self):
        self.assertEqual(self.problems(HEAD + SKIPS, {"*": "No input."}, named=False), [])
        self.assert_problem("now runs tests", HEAD + PASSES, {"*": "No input."}, named=False)

    def test_listed_test_is_left_out(self):
        self.assertEqual(self.problems(HEAD + PASSES + FAILS, {"test_fails": "Known."}), [])
        self.assertIn("not run: test_fails. Known.", self.output.getvalue())
        self.assert_problem("ended before", HEAD + PASSES, {"test_fails": "Known."})
        self.assertIn("has no test test_fails", self.output.getvalue())


if __name__ == "__main__":
    unittest.main()
