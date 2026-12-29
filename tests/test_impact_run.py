from pathlib import Path
import os
import shutil
import subprocess
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
MAIN = """
def main (args : List String) : IO Unit := do
  let output :: _ := args.reverse | throw (IO.userError "missing output")
  IO.FS.createDirAll output
  IO.FS.writeFile (System.FilePath.mk output / "version") "1"
"""
READER = """
run_cmd do
  let some folder ← IO.getEnv "NOCTIUM_TOTAL_SUPPLY_FIXTURE_DIR" | throwError "missing folder"
  let version ← IO.FS.readFile (System.FilePath.mk folder / "version")
  unless version == "1" do throwError "wrong version {version}"
"""
FILES = {
    "lakefile.lean": "import Lake\nopen Lake DSL\npackage noctium\nlean_lib Noctium\nlean_exe noctium where\n  root := `NoctiumMain\n",
    "Noctium.lean": "import Noctium.Base\n",
    "Noctium/Base.lean": "def base := 1\n",
    "NoctiumMain.lean": MAIN,
    "tests/Good.lean": "import Noctium.Base\n#guard base == 1\n",
    "tests/Wrong.lean": "import Noctium.Base\n#guard base == 2\n",
    "tests/Token.lean": "import Lean\n" + READER,
    "tests/Prepared.lean": "import Noctium.Base\n#guard base == 1\n",
    "tests/lean-expected-failures.json": '{"tests/Wrong.lean": {"errors": ["Expression"]}}\n',
    ".github/workflows/ci.yml": "jobs:\n  lean:\n    steps:\n      - run: lake env lean tests/Prepared.lean\n",
    ".gitignore": ".lake/\nbuild/\n__pycache__/\n",
    "docs/note.md": "A note.\n",
}
TABLES = ("PREPARED", "CELL_WARNINGS", "OPEN_PROOFS")


def small_tables(text):
    lines, kept, inside = text.splitlines(), [], False
    for line in lines:
        name = line.split(" = ")[0]
        if name in TABLES and line.endswith("{"):
            kept.append(f"{name} = " + ('{"tests/Prepared.lean": ("ci:lean", None)}' if name == "PREPARED" else "{}"))
            inside = True
        elif inside:
            inside = line != "}"
        else:
            kept.append(line)
    return "\n".join(kept) + "\n"


class RunTest(unittest.TestCase):
    def setUp(self):
        parent = ROOT / "build/experiments"
        parent.mkdir(parents=True, exist_ok=True)
        directory = tempfile.TemporaryDirectory(dir=parent)
        self.addCleanup(directory.cleanup)
        self.root = Path(directory.name)
        for name, text in FILES.items():
            self.write(name, text)
        for name in ("lean-toolchain", "lake-manifest.json", "runtime/Cargo.toml"):
            self.write(name, (ROOT / name).read_text())
        shutil.copytree(ROOT / "scripts/code_rules", self.root / "scripts/code_rules", ignore=shutil.ignore_patterns(".*"))
        for script in (ROOT / "scripts").glob("*.py"):
            text = script.read_text()
            self.write(f"scripts/{script.name}", small_tables(text) if script.name == "check-unrun-lean.py" else text)
        self.git("init", "-q")
        self.commit()

    def write(self, name, text):
        path = self.root / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(text)

    def git(self, *args):
        subprocess.run(["git", *args], cwd=self.root, check=True)

    def commit(self):
        self.git("add", ".")
        self.git("-c", "user.name=t", "-c", "user.email=t@t", "commit", "-qm", "state")

    def run_lean(self):
        env = {key: value for key, value in os.environ.items() if not key.startswith(("LAKE_", "LEAN_"))}
        env["LEAN_NUM_THREADS"] = "3"
        done = subprocess.run([sys.executable, "-B", "scripts/impact.py", "--base", "HEAD", "--run-lean", "--jobs", "2"],
                              cwd=self.root, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
        return done.returncode, done.stdout

    def test_impact_builds_an_unimported_library_change(self):
        module = "Noctium/Unreferenced.lean"
        self.write(module, "def forgotten : Nat := true\n")
        code, output = self.run_lean()
        self.assertEqual(code, 1, output)
        self.assertIn(module + ":", output)
        self.write(module, "def forgotten : Nat := 1\n")
        code, output = self.run_lean()
        self.assertEqual(code, 0, output)
        self.assertTrue((self.root / ".lake/build/lib/lean/Noctium/Unreferenced.olean").is_file())

    def test_proofs_builds_even_an_unimported_library_file(self):
        for name in ("lakefile.lean", "scripts/proofs/check-lake-target.py"):
            self.write(name, (ROOT / name).read_text())
        self.write("proofs/Example.lean", "import Noctium.Base\n#guard base == 1\n")
        module = "Noctium/Unreferenced.lean"
        env = {key: value for key, value in os.environ.items() if not key.startswith(("LAKE_", "LEAN_"))}

        def build():
            return subprocess.run(["lake", "build", "Proofs"], cwd=self.root, env=env,
                                  stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)

        self.write(module, "def forgotten : Nat := true\n")
        broken = build()
        self.assertEqual(broken.returncode, 1, broken.stdout)
        self.assertIn("Noctium/Unreferenced.lean:", broken.stdout)
        self.write(module, "def forgotten : Nat := 1\n")
        fixed = build()
        self.assertEqual(fixed.returncode, 0, fixed.stdout)
        self.assertRegex(fixed.stdout, r"ok \S+ proofs/Example\.lean")
        self.assertTrue((self.root / ".lake/build/lib/lean/Noctium/Unreferenced.olean").is_file())

    def test_a_full_run_compiles_a_new_broken_test(self):
        self.write("tests/New.lean", "import Noctium.Base\n#guard base == 3\n")
        self.write("tests/lean-expected-failures.json", FILES["tests/lean-expected-failures.json"] + "\n")
        code, output = self.run_lean()
        self.assertEqual(code, 1, output)
        self.assertIn("Everything must run", output)
        self.assertRegex(output, r"FAIL \S+ tests/New\.lean")

    def test_the_compiler_is_built_before_it_emits(self):
        self.assertFalse((self.root / ".lake/build/bin/noctium").exists())
        self.write("docs/note.md", "Another note.\n")
        code, output = self.run_lean()
        self.assertEqual(code, 0, output)
        self.assertRegex(output, r"ok \S+ tests/Token\.lean")
        self.write("NoctiumMain.lean", MAIN.replace('"1"', '"2"'))
        code, output = self.run_lean()
        self.assertEqual(code, 1, output)
        self.assertIn("wrong version 2", output)

    def test_a_selected_file_without_a_result_is_named(self):
        script = "scripts/check-unrun-lean.py"
        text = (self.root / script).read_text()
        for kept, lost in (
            ("RESULTS.add(job[1])", 'RESULTS.update({job[1]} - {"tests/Good.lean"})'),
            ("for name in sources if name not in used", 'for name in sources if name not in used | {"tests/Good.lean"}'),
        ):
            with self.subTest(kept):
                self.assertEqual(text.count(kept), 1)
                self.write(script, text.replace(kept, lost))
                code, output = self.run_lean()
                self.assertEqual(code, 1, output)
                self.assertIn("NO RESULT tests/Good.lean, and no other job runs it", output)
                self.assertNotIn("NO RESULT tests/Wrong.lean", output)
                self.assertNotIn("NO RESULT tests/Prepared.lean", output)

    def test_a_deleted_expected_failure_is_refused(self):
        (self.root / "tests/Wrong.lean").unlink()
        code, output = self.run_lean()
        self.assertEqual(code, 1, output)
        self.assertIn("diagnostic expectations name missing files", output)

    def test_a_prepared_source_needs_its_job(self):
        self.write("tests/Prepared.lean", FILES["tests/Prepared.lean"] + "#guard base < 2\n")
        code, output = self.run_lean()
        self.assertEqual(code, 3, output)
        self.assertIn("NOT RUN tests/Prepared.lean, job ci:lean runs it", output)
        self.git("checkout", "-q", ".")
        self.write("tests/Good.lean", FILES["tests/Good.lean"] + "#guard base < 2\n")
        code, output = self.run_lean()
        self.assertEqual(code, 0, output)


if __name__ == "__main__":
    unittest.main()
