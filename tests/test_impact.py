from pathlib import Path
import runpy
import subprocess
import tempfile
import unittest

IMPACT = runpy.run_path(str(Path(__file__).resolve().parents[1] / "scripts/impact.py"))
FILES = {
    "Noctium/Base.lean": "def base := 1\n",
    "Noctium/Middle.lean": "public import Noctium.Base\n",
    "Noctium/Alone.lean": "def alone := 1\n",
    "tests/Deep.lean": "import Noctium.Middle\n",
    "tests/Alone.lean": "import Noctium.Alone\n",
    "tests/pair/Left.lean": "def left := 1\n",
    "tests/pair/Right.lean": "import Left\n",
    "tests/Data.lean": '#eval IO.FS.readFile "tests/fixtures/one.json"\n',
    "tests/Folder.lean": '#eval read "tests/fixtures" name\n',
    "tests/Given.lean": '#eval IO.getEnv "ARTIFACTS"\n',
    "tests/fixtures/one.json": "{}\n",
    "tests/fixtures/two.json": "{}\n",
    "tests/test_scan.py": "from pathlib import Path\nPath('.').glob('*')\n",
    "scripts/run-python-tests.py": "import unittest\n",
    "scripts/check-unrun-lean.py": "import json\n",
    "runtime/src/lib.rs": "pub mod codec;\n",
    "runtime/src/codec.rs": 'const FORM: &str = include_str!("../forms/codec.txt");\n',
    "runtime/forms/codec.txt": "form\n",
    "runtime/tests/first.rs": 'mod common;\nconst CASE: &str = include_str!("fixtures/case.json");\n',
    "runtime/tests/second.rs": '#[path = "shared/part.rs"]\nmod part;\n',
    "runtime/tests/common/mod.rs": "pub fn help() {}\n",
    "runtime/tests/shared/part.rs": "pub fn part() {}\n",
    "runtime/tests/fixtures/case.json": "{}\n",
    "tests/view.test.mjs": 'import "../sdk/view.mjs";\n',
    "sdk/view.mjs": "export const view = 1;\n",
    "docs/note.md": "A note.\n",
    "tools/unnamed.cfg": "x\n",
    "lean-toolchain": "v1\n",
}
ALWAYS = {"lean:tests/Given.lean", "python:tests/test_scan.py"}


class ImpactTest(unittest.TestCase):
    def setUp(self):
        directory = tempfile.TemporaryDirectory()
        self.addCleanup(directory.cleanup)
        self.root = Path(directory.name)
        for name, text in FILES.items():
            self.write(name, text)
        self.git("init", "-q")
        self.git("add", ".")
        self.git("-c", "user.name=t", "-c", "user.email=t@t", "commit", "-qm", "start")

    def write(self, name, text):
        path = self.root / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(text)

    def git(self, *args):
        subprocess.run(["git", *args], cwd=self.root, check=True)

    def reach(self, *changed):
        full, found = IMPACT["reached"](self.root, set(changed))
        return full, set(found) - ALWAYS - {"output:committed"}

    def test_an_import_of_an_import_reaches_the_test(self):
        self.assertEqual(self.reach("Noctium/Base.lean"), ("", {"lean:tests/Deep.lean"}))
        self.assertEqual(self.reach("Noctium/Alone.lean"), ("", {"lean:tests/Alone.lean"}))

    def test_a_bare_import_reaches_the_file_beside_it(self):
        self.assertEqual(self.reach("tests/pair/Left.lean"),
                         ("", {"lean:tests/pair/Left.lean", "lean:tests/pair/Right.lean"}))

    def test_a_named_file_and_a_named_folder_are_inputs(self):
        self.assertEqual(self.reach("tests/fixtures/one.json"), ("", {"lean:tests/Data.lean", "lean:tests/Folder.lean"}))
        self.assertEqual(self.reach("tests/fixtures/two.json"), ("", {"lean:tests/Folder.lean"}))

    def test_a_test_that_lists_files_or_takes_outside_input_always_runs(self):
        for name in ("docs/note.md", "Noctium/Alone.lean"):
            self.assertLessEqual(ALWAYS, set(IMPACT["reached"](self.root, {name})[1]))
        self.assertEqual(IMPACT["reached"](self.root, set()), ("", {}))

    def test_rust_modules_fixtures_and_the_library(self):
        every = {"rust:runtime/src/lib.rs", "rust:runtime/tests/first.rs", "rust:runtime/tests/second.rs"}
        for name in ("runtime/src/codec.rs", "runtime/forms/codec.txt"):
            self.assertEqual(self.reach(name), ("", every))
        for name in ("runtime/tests/common/mod.rs", "runtime/tests/fixtures/case.json"):
            self.assertEqual(self.reach(name), ("", {"rust:runtime/tests/first.rs"}))
        self.assertEqual(self.reach("runtime/tests/shared/part.rs"), ("", {"rust:runtime/tests/second.rs"}))

    def test_a_lean_change_needs_the_comparison_of_committed_output(self):
        self.assertIn("output:committed", IMPACT["reached"](self.root, {"Noctium/Alone.lean"})[1])
        self.assertNotIn("output:committed", IMPACT["reached"](self.root, {"docs/note.md"})[1])

    def test_a_node_test_reads_its_module(self):
        self.assertEqual(self.reach("sdk/view.mjs"), ("", {"node:tests/view.test.mjs"}))

    def test_a_python_runner_is_an_input_of_its_tests(self):
        self.write("tests/test_scan.py", "import unittest\n")
        self.write("scripts/run-python-tests.py", "import helper\n")
        self.write("scripts/helper.py", "import unittest\n")
        self.assertIn("python:tests/test_scan.py", IMPACT["reached"](self.root, {"scripts/helper.py"})[1])

    def test_what_the_map_cannot_judge_runs_everything(self):
        self.write("new.cfg", "x\n")
        self.assertIn("decides", self.reach("lean-toolchain")[0])
        self.assertIn("no rule covers", self.reach("tools/unnamed.cfg")[0])
        self.assertIn("no rule covers", self.reach("new.cfg")[0])
        self.assertIn("is gone", self.reach("Noctium/Gone.lean")[0])
        self.assertEqual(self.reach("docs/note.md"), ("", set()))

    def test_a_new_test_and_an_uncommitted_edit_are_seen(self):
        self.write("tests/New.lean", "import Noctium.Alone\n")
        self.write("Noctium/Base.lean", "def base := 2\n")
        changed = IMPACT["changed_since"](self.root, "HEAD")
        self.assertEqual(changed, {"tests/New.lean", "Noctium/Base.lean"})
        self.assertEqual(self.reach(*changed), ("", {"lean:tests/New.lean", "lean:tests/Deep.lean"}))


if __name__ == "__main__":
    unittest.main()
