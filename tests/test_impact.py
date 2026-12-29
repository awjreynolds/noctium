import contextlib
import io
from pathlib import Path
import runpy
import subprocess
import sys
import tempfile
import unittest
from unittest import mock

SCRIPTS = Path(__file__).resolve().parents[1] / "scripts"
sys.path.insert(0, str(SCRIPTS))
IMPACT = runpy.run_path(str(SCRIPTS / "impact.py"))
FILES = {
    "Noctium/Base.lean": "def base := 1\n",
    "Noctium/Middle.lean": "module\npublic import/- edge -/\n  Noctium.«Base»\n",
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
    "sdk/typescript/src/transaction.ts": "export const approvals = 1;\n",
    "sdk/typescript/test/approval.test.mjs": 'import "../dist/transaction.js";\n',
    "sdk/web/plain.test.mjs": "const name = 1;\n",
    "tests/built.test.mjs": 'import "../sdk/typescript/dist/other.js";\n',
    "tests/ReadsLean.lean": '#eval IO.FS.readFile "tests/Alone.lean"\n',
    "scripts/code_rules/uv.lock": "x\n",
    "scripts/check-runtime-suites.py": "import json\n",
    "tests/names_all.test.mjs": 'const a = ["scripts/code_rules/uv.lock", "scripts/check-runtime-suites.py"];\n',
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
        self.assertEqual(self.reach("tests/Alone.lean"), ("", {"lean:tests/Alone.lean", "lean:tests/ReadsLean.lean"}))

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
        self.assertEqual(self.reach("sdk/view.mjs"),
                         ("", {"node:tests/view.test.mjs", "node:tests/built.test.mjs",
                               "node:sdk/typescript/test/approval.test.mjs", "node:sdk/web/plain.test.mjs"}))
        self.assertEqual(self.reach("tests/view.test.mjs"), ("", {"node:tests/view.test.mjs"}))

    def test_built_javascript_stands_for_every_sdk_source(self):
        self.assertEqual(self.reach("sdk/typescript/src/transaction.ts"),
                         ("", {"node:sdk/typescript/test/approval.test.mjs", "node:sdk/web/plain.test.mjs",
                               "node:tests/built.test.mjs"}))

    def test_locks_runners_and_unread_files_run_everything(self):
        self.write("Noctium/unknown.cfg", "x\n")
        self.write("site/tool.js", "x\n")
        for name in ("scripts/code_rules/uv.lock", "scripts/check-runtime-suites.py", "Noctium/unknown.cfg", "site/tool.js"):
            full, found = IMPACT["reached"](self.root, {name})
            self.assertTrue(full, name)
            self.assertLessEqual({"lean:tests/Deep.lean", "rust:runtime/tests/first.rs", "output:committed"}, set(found))

    def test_a_full_run_keeps_a_new_test(self):
        self.write("tests/New.lean", "broken\n")
        self.write("lean-toolchain", "v2\n")
        full, found = IMPACT["reached"](self.root, IMPACT["changed_since"](self.root, "HEAD"))
        self.assertIn("decides", full)
        self.assertIn("lean:tests/New.lean", found)

    def test_a_python_runner_is_an_input_of_its_tests(self):
        self.write("tests/test_scan.py", "import unittest\n")
        self.write("scripts/run-python-tests.py", "import helper\n")
        self.write("scripts/helper.py", "import unittest\n")
        full, found = IMPACT["reached"](self.root, {"scripts/helper.py"})
        self.assertEqual(full, "")
        self.assertIn("python:tests/test_scan.py", found)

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

    def test_the_list_names_the_steps_of_the_shared_map(self):
        self.write("Noctium/Alone.lean", "def alone := 2\n")
        settings, shown = IMPACT["main"].__globals__, io.StringIO()
        steps = mock.Mock(return_value=("", {"step:R1": {"Noctium/Alone.lean"}}))
        with (mock.patch.dict(settings, {"ROOT": self.root}), mock.patch("sys.argv", ["impact.py", "--base", "HEAD"]),
              mock.patch.object(settings["evidence_touch"], "reached", steps), contextlib.redirect_stdout(shown)):
            self.assertEqual(IMPACT["main"](), 0)
        steps.assert_called_once_with(self.root, {"Noctium/Alone.lean"})
        self.assertIn("lean: 2\n  tests/Alone.lean\n  tests/Given.lean\n", shown.getvalue())
        self.assertIn("step: 1\n  R1\n", shown.getvalue())

    def test_session_inventory_matches_ci_and_refresh(self):
        root = SCRIPTS.parent
        ci = (root / ".github/workflows/ci.yml").read_text()
        command, = [line.strip() for line in ci.splitlines() if "node --test tests/project-session" in line]
        files = {str(path.relative_to(root)) for path in root.glob(command.split()[-1])}
        module = "sdk/node/project.mjs"
        inventory = IMPACT["Map"](root, files | {module})
        chosen = {name for kind, name in inventory.checks().values()
                  if kind == "node" and module in inventory.built(kind, name)[0]}
        self.assertEqual(chosen, files)
        self.assertLessEqual({"tests/project-session.test.mjs", "tests/project-session-hosts.test.mjs"}, files)
        self.assertIn(command, (SCRIPTS / "evidence-steps.sh").read_text().split("  R4)")[1].split(";;")[0])


if __name__ == "__main__":
    unittest.main()
