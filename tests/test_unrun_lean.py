import importlib.util
from pathlib import Path
import subprocess
import tempfile
import unittest


SCRIPT = Path(__file__).resolve().parents[1] / "scripts/check-unrun-lean.py"
SPEC = importlib.util.spec_from_file_location("check_unrun_lean", SCRIPT)
check = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(check)


class UnrunLeanTests(unittest.TestCase):
    def setUp(self):
        temporary = tempfile.TemporaryDirectory()
        self.addCleanup(temporary.cleanup)
        self.root = Path(temporary.name)
        subprocess.run(["git", "init", "-q", self.root], check=True)

    def unrun(self, files):
        for name, text in files.items():
            path = self.root / name
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(text)
        found = check.repository_files(self.root)
        graph = check.imports(self.root, {name for name in found if name.endswith(".lean")})
        return check.unrun(self.root, found, graph), graph

    def test_new_files_are_found_and_named_or_imported_files_are_not(self):
        sources, _ = self.unrun(
            {
                ".github/workflows/ci.yml": "run: lake env lean tests/Named.lean\n",
                "scripts/replay.sh": "# tests/Commented.lean\nlake build proofs.Module\n",
                "scripts/check-lean.sh": "lean tests/Local.lean\n",
                "tests/Named.lean": "import tests.Imported\nimport Sibling\n",
                "tests/Imported.lean": "",
                "tests/Sibling.lean": "",
                "tests/Commented.lean": "",
                "tests/Local.lean": "",
                "tests/deep/New.lean": "import Noctium.Frontend\n",
                "proofs/Module.lean": "",
                "proofs/New.lean": "",
                "examples/Other.lean": "",
            }
        )
        self.assertEqual(
            sources,
            ["proofs/New.lean", "tests/Commented.lean", "tests/Local.lean", "tests/deep/New.lean"],
        )

    def test_imports_compile_first_under_the_name_each_importer_uses(self):
        sources, graph = self.unrun(
            {
                "tests/User.lean": "import Sibling\n",
                "proofs/User.lean": "import tests.Sibling\n",
                "tests/Sibling.lean": "import examples.Base\n",
                "examples/Base.lean": "",
            }
        )
        base = ("examples.Base", "examples/Base.lean")
        self.assertEqual(
            check.jobs_for(sources, graph),
            {
                ("tests.User", "tests/User.lean"): {("Sibling", "tests/Sibling.lean")},
                ("proofs.User", "proofs/User.lean"): {("tests.Sibling", "tests/Sibling.lean")},
                ("Sibling", "tests/Sibling.lean"): {base},
                ("tests.Sibling", "tests/Sibling.lean"): {base},
                base: set(),
            },
        )

    def test_expected_errors_must_match_one_for_one(self):
        one = "tests/A.lean:1:0: error: first\n  detail\ntests/A.lean:2:0: warning: other\n"
        two = one + "tests/A.lean:3:0: error(lean.unknown): second\n"
        self.assertIsNone(check.problem(0, "", []))
        self.assertIsNone(check.problem(1, two, ["first", "second"]))
        for code, output, errors in [
            (1, one, []),
            (124, "no result", []),
            (0, "", ["first"]),
            (1, two, ["first"]),
            (1, one, ["first", "second"]),
            (1, two, ["second", "first"]),
            (1, one, ["other"]),
            (124, "no result", ["first"]),
        ]:
            with self.subTest(code=code, errors=errors):
                self.assertIsNotNone(check.problem(code, output, errors))


if __name__ == "__main__":
    unittest.main()
