"""Exercise local Lean replay scheduling with disposable compiler stand-ins."""

import hashlib
import os
from pathlib import Path
import runpy
import subprocess
import tempfile
import unittest
from unittest import mock


ROOT = Path(__file__).resolve().parents[1]
CLOSURE = ROOT / "scripts/proofs/mint-source-closure.sh"
MODULES = {
    "examples/Base.lean": "import Noctium.Compiler\n",
    "proofs/Left.lean": "import examples.Base\n",
    "proofs/Right.lean": "import examples.Base\n",
    "proofs/Final.lean": "import proofs.Left proofs.Right\n",
}


class ProofClosure(unittest.TestCase):
    def setUp(self):
        experiments = ROOT / "build/experiments"
        experiments.mkdir(parents=True, exist_ok=True)
        temporary = tempfile.TemporaryDirectory(dir=experiments)
        self.addCleanup(temporary.cleanup)
        self.base = Path(temporary.name)
        self.scratch = self.base / "isolated"
        self.scratch.mkdir()
        for name, source in MODULES.items():
            path = self.base / name
            path.parent.mkdir(exist_ok=True)
            path.write_text(source)
        for name in ("Compiler", "Cli", "Frontend", "Semantics"):
            path = self.base / f"Noctium/{name}.lean"
            path.parent.mkdir(exist_ok=True)
            path.touch()
        self.tool("lake", """
case "$1" in
  build)
    echo built
    touch lake.called
    if [[ "$MODE" = changed_root ]]; then echo changed >> Noctium/Cli.lean; fi
    ;;
  env) echo "$PWD/shared" ;;
  *) exit 1 ;;
esac
""")
        self.tool("lean", r"""
if [[ "$MODE" = synchronous ]]; then
  test "$1" = -D
  test "$2" = Elab.async=false
  shift 2
fi
test "$1" = -o
target=$2
module=$(basename "$3" .lean)
test "$LEAN_PATH" = "$PWD/isolated/oleans:$PWD/shared"
echo "$module" >> started
for dep in $(sed -n 's/^import //p' "$3"); do
  case "$dep" in
    Noctium.*) continue ;;
  esac
  path=$(echo "$dep" | tr . /)
  test -s "isolated/oleans/$path.olean"
done
if [[ "$module" = Left || "$module" = Right ]]; then
  touch "$module.ready"
  if [[ "$MODE" = parallel || "$MODE" = failure ]]; then
    for ((i=0; i<200; i++)); do
      if [[ -f Left.ready && -f Right.ready ]]; then break; fi
      sleep 0.01
    done
    test -f Left.ready && test -f Right.ready || exit 13
  fi
fi
if [[ "$module" = Left ]]; then
  case "$MODE" in
    failure) echo "fixture compiler failure" >&2; exit 17 ;;
    missing) exit 0 ;;
    empty) touch "$target"; exit 0 ;;
    linked) ln -s "$PWD/proofs/Left.lean" "$target"; exit 0 ;;
    changed) echo "-- changed" >> examples/Base.lean ;;
  esac
fi
if [[ "$module" = Right && "$MODE" = failure ]]; then
  sleep 0.1
  touch joined
fi
echo compiled > "$target"
""")

    def tool(self, name, body):
        path = self.base / name
        path.write_text("#!/bin/bash\nset -eu\n" + body)
        path.chmod(0o700)

    def replay(self, jobs=None, mode="ordinary", roots=("proofs.Final",)):
        env = dict(PATH=f"{self.base}{os.pathsep}{os.environ['PATH']}", MODE=mode)
        if jobs is not None:
            env["NOCTIUM_PROOF_JOBS"] = jobs
        return subprocess.run(
            ["bash", "-euc", 'scratch="$PWD/isolated"; source "$1" --proof-only "${@:2}"',
             "replay", str(CLOSURE), *roots],
            env=env, cwd=self.base, capture_output=True, text=True, timeout=20)

    def check_success(self, result):
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        digests = [f"{hashlib.sha256(body.encode()).hexdigest()}  {name}"
                   for name, body in MODULES.items()]
        self.assertEqual([line for line in result.stdout.splitlines() if line.endswith(".lean")],
                         digests)
        self.assertEqual((self.scratch / "local-order").read_text().splitlines(), list(MODULES))
        for name in MODULES:
            self.assertTrue((self.scratch / "oleans" / name).with_suffix(".olean.log").is_file())

    def test_default_serial_and_single_compile_of_diamond(self):
        self.check_success(self.replay())
        self.assertEqual((self.base / "started").read_text().splitlines(),
                         ["Base", "Left", "Right", "Final"])

    def test_synchronous_elaboration_for_each_worker(self):
        self.check_success(self.replay("2", "synchronous", ("--sync-elab", "proofs.Final")))

    def test_independent_siblings_overlap_and_join_before_final(self):
        self.check_success(self.replay("2", "parallel"))
        ran = (self.base / "started").read_text().splitlines()
        self.assertEqual(ran[0], "Base")
        self.assertCountEqual(ran[1:3], ["Left", "Right"])
        self.assertEqual(ran[3:], ["Final"])

    def check_control(self):
        control = ProofClosure()
        self.addCleanup(control.doCleanups)
        control.setUp()
        control.check_success(control.replay("2"))

    def test_invalid_jobs_fail_before_build(self):
        self.check_control()
        for jobs in ("", "0", "5", "two", "-1", "1.5"):
            with self.subTest(jobs=jobs):
                result = self.replay(jobs)
                self.assertEqual(result.returncode, 2)
                self.assertIn("NOCTIUM_PROOF_JOBS must be 1, 2, 3 or 4", result.stderr)
                self.assertFalse((self.base / "lake.called").exists())

    def test_failure_waits_for_running_sibling_and_stops_dependants(self):
        result = self.replay("2", "failure")
        self.assertEqual(result.returncode, 1)
        self.assertIn("fixture compiler failure", result.stdout + result.stderr)
        self.assertTrue((self.base / "joined").is_file())
        self.assertNotIn("Final", (self.base / "started").read_text())

    def test_stale_target_rejected(self):
        self.check_control()
        output = self.scratch / "oleans/examples/Base.olean"
        output.parent.mkdir(parents=True)
        output.write_text("old")
        result = self.replay("2")
        self.assertEqual(result.returncode, 1)
        self.assertIn(str(self.scratch / "oleans"), result.stderr)
        self.assertIn("File exists", result.stderr)
        self.assertEqual(output.read_text(), "old")

    def test_changed_source_is_rejected(self):
        self.check_control()
        result = self.replay("2", "changed")
        self.assertEqual(result.returncode, 1)
        self.assertIn("proof source changed during replay: examples/Base.lean", result.stderr)

    def test_implicit_lake_root_checked_before_first_local_module(self):
        result = self.replay("4", "changed_root")
        self.assertEqual(result.returncode, 1)
        self.assertIn("proof source changed during replay: Noctium/Cli.lean", result.stderr)
        self.assertFalse((self.base / "started").exists())

    def test_missing_proof_root_rejected(self):
        result = self.replay(roots=())
        self.assertEqual(result.returncode, 1)
        self.assertIn("expected at least one local mint proof root", result.stderr)
        self.assertFalse((self.base / "lake.called").exists())

    def test_indented_imports_and_trailing_comments(self):
        (self.base / "proofs/Final.lean").write_text(
            "  public import proofs.Left -- left branch\n\timport\tproofs.Right\n")
        result = self.replay("3")
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertEqual((self.scratch / "local-order").read_text().splitlines(), list(MODULES))

    def test_cycle_rejected_before_lake(self):
        (self.base / "proofs/Right.lean").write_text("import proofs.Final\n")
        result = self.replay("4")
        self.assertEqual(result.returncode, 1)
        self.assertIn("cyclic mint import", result.stderr)
        self.assertFalse((self.base / "lake.called").exists())

    def test_missing_output(self):
        self.assert_invalid_output("missing")

    def test_empty_output(self):
        self.assert_invalid_output("empty")

    def test_linked_output(self):
        self.assert_invalid_output("linked")

    def assert_invalid_output(self, mode):
        self.check_control()
        result = self.replay("2", mode)
        self.assertEqual(result.returncode, 1)
        self.assertIn(f"invalid isolated Lean output: {self.scratch}/oleans/proofs/Left.olean", result.stderr)
        self.assertNotIn("Final", (self.base / "started").read_text())


class ModuleLists(unittest.TestCase):
    """The hand-written module lists of the replay scripts name every import in time."""

    def setUp(self):
        temporary = tempfile.TemporaryDirectory()
        self.addCleanup(temporary.cleanup)
        self.base = Path(temporary.name).resolve()
        self.module = runpy.run_path(str(ROOT / "scripts/proofs/check-module-lists.py"))
        for name, source in MODULES.items():
            self.write(name, source)
        self.write("scripts/Driver.lean", "import proofs.Final\n")

    def write(self, name, text):
        path = self.base / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(text)
        return path

    def faults(self, script):
        path = self.write("scripts/replay.sh", script)
        with mock.patch.dict(self.module["check"].__globals__, ROOT=self.base):
            return self.module["check"]([path])[0]

    def test_every_script_of_the_repository_is_complete(self):
        faults, scripts, sources = self.module["check"](self.module["first_scripts"]())
        self.assertEqual(faults, [])
        self.assertGreater(scripts, 40)
        self.assertGreater(sources, 500)

    def test_every_proof_of_the_repository_is_compiled_by_a_workflow(self):
        self.assertEqual(self.module["unreached"](ROOT), [])

    def test_a_proof_that_no_workflow_reaches_fails_by_name(self):
        subprocess.run(["git", "init", "-q", self.base], check=True)
        self.write("scripts/local.sh", "lean proofs/Final.lean\n")
        self.write("scripts/replay.sh", "lean proofs/Left.lean\n")
        run = "jobs:\n  lean:\n    steps:\n      - run: bash scripts/replay.sh\n"
        self.write(".github/workflows/ci.yml", run + "# scripts/check-unrun-lean.py\n")
        self.assertEqual(self.module["unreached"](self.base), [
            f"proofs/{name}.lean: no script that a workflow runs compiles this proof"
            for name in ("Final", "Right")])
        script = (ROOT / "scripts/check-unrun-lean.py").read_text()
        for name in ("check-runtime-suites", "lean_imports", "rust_test_inventory", "started_by"):
            self.write(f"scripts/{name}.py", (ROOT / f"scripts/{name}.py").read_text())
        self.write("lean-toolchain", (ROOT / "lean-toolchain").read_text())
        self.write("scripts/check-unrun-lean.py", script)
        self.write(".github/workflows/ci.yml", run + "      - run: scripts/check-unrun-lean.py\n")
        self.assertEqual(self.module["unreached"](self.base), [])
        self.write("scripts/check-unrun-lean.py", script.replace(
            "\nEXERCISES = ",
            '\nPREPARED = {**PREPARED, "proofs/Final.lean": ("ci:lean", None)}\nEXERCISES = '))
        with mock.patch.dict(self.module["unreached"].__globals__, ROOT=self.base):
            self.assertEqual(self.module["unreached"](self.base), [
                "proofs/Final.lean: no script that a workflow runs compiles this proof"])

    LOOP = """for module in examples/Base proofs/{Left,Right,Final}; do
  lean -o "$scratch/$module.olean" \\
    "$module.lean"
done
lean --run scripts/Driver.lean
"""

    def test_a_complete_list_passes(self):
        self.assertEqual(self.faults(self.LOOP), [])

    def test_a_missing_module_fails(self):
        self.assertEqual(self.faults(self.LOOP.replace("Left,", "")), [
            "scripts/replay.sh: proofs/Final.lean imports proofs.Left, which is not compiled before it"])

    def test_a_module_after_its_importer_fails(self):
        self.assertEqual(len(self.faults(self.LOOP.replace("Right,Final", "Final,Right"))), 1)

    def test_a_driver_run_needs_its_import(self):
        self.assertEqual(self.faults(self.LOOP.replace(",Final", "")), [
            "scripts/replay.sh: scripts/Driver.lean imports proofs.Final, which is not compiled before it"])

    def test_a_short_import_name_needs_its_module(self):
        self.write("scripts/Evidence.lean", "import proofs.Final\n")
        self.write("scripts/Driver.lean", "import Evidence\n")
        script = self.LOOP.replace(
            "lean --run", 'lean -o "$scratch/Evidence.olean" scripts/Evidence.lean\nlean --run')
        self.assertEqual(self.faults(script), [])
        self.assertEqual(self.faults(self.LOOP), [
            "scripts/replay.sh: scripts/Driver.lean imports Evidence, which is not compiled before it"])

    def test_a_loop_over_a_directory_compiles_each_file_in_it(self):
        self.write("contracts/Shared.lean", "import examples.Base\n")
        self.write("proofs/Left.lean", "import contracts.Shared\n")
        script = """lean -o "$scratch/examples/Base.olean" examples/Base.lean
for source in contracts/*.lean; do
  lean -o "$scratch/${source%.lean}.olean" "$source"
done
lean proofs/Left.lean
"""
        self.assertEqual(self.faults(script), [])
        self.assertEqual(self.faults(script.replace("contracts/*", "examples/*")), [
            "scripts/replay.sh: proofs/Left.lean imports contracts.Shared, which is not compiled before it"])

    def test_the_compiler_needs_the_imports_of_its_source(self):
        script = self.LOOP.replace("lean --run", ".lake/build/bin/noctium compile")
        self.assertEqual(self.faults(script), [])
        self.assertEqual(self.faults(script.replace(",Final", "")), [
            "scripts/replay.sh: scripts/Driver.lean imports proofs.Final, which is not compiled before it"])

    def test_a_command_inside_a_quoted_shell_is_read(self):
        script = self.LOOP.replace("lean --run scripts/Driver.lean",
                                   "sh -c 'LEAN_PATH=$1 lean --run scripts/Driver.lean'")
        self.assertEqual(self.faults(script), [])
        self.assertEqual(len(self.faults(script.replace(",Final", ""))), 1)

    def test_nested_jobs_after_an_empty_array_follow_each_invocation(self):
        script = """launch() {
  local -a pids=()
  for job in "$@"; do
    ("$job") &
    pids+=("$!")
  done
}
group() {
  base() {
    lean -o examples/Base.olean examples/Base.lean
  }
  launch base
}
launch group
lean proofs/Left.lean
"""
        self.assertEqual(self.faults(script), [])
        self.assertEqual(self.faults(script.replace("  launch base", "")), [
            "scripts/replay.sh: proofs/Left.lean imports examples.Base, which is not compiled before it"])

    def test_functions_arrays_and_called_scripts_are_followed(self):
        self.write("scripts/base.sh", 'lean -o "$1/examples/Base.olean" examples/Base.lean\n')
        script = """bash scripts/base.sh "$scratch"
check=(lean -D warningAsError=true)
build() {
  local folder=$1 name
  shift
  for name in "$@"; do
    "${check[@]}" -o "$scratch/$folder/$name.olean" "$folder/$name.lean"
  done
}
build proofs Left Right Final
"""
        self.assertEqual(self.faults(script), [])
        self.assertEqual(len(self.faults(script.replace("Left Right", "Right"))), 1)
        self.assertEqual(len(self.faults(script.partition("\n")[2])), 2)

    def test_a_called_script_with_its_own_directory_shares_nothing(self):
        own = 'scratch=$(mktemp -d)\nlean -o "$scratch/examples/Base.olean" examples/Base.lean\n'
        self.write("scripts/base.sh", own)
        self.assertEqual(len(self.faults("bash scripts/base.sh\nlean proofs/Left.lean\n")), 1)

    def test_the_mint_closure_compiles_the_imports_of_its_roots(self):
        self.write("scripts/proofs/mint-source-closure.sh", "")
        source = "source scripts/proofs/mint-source-closure.sh --proof-only proofs.Left\n"
        self.assertEqual(self.faults(source + "lean proofs/Left.lean\n"), [])
        self.assertEqual(self.faults(source + "lean proofs/Final.lean\n"), [
            "scripts/replay.sh: proofs/Final.lean imports proofs.Right, which is not compiled before it"])

    def test_an_unknown_module_name_is_refused(self):
        with self.assertRaisesRegex(self.module["Unreadable"], r"unknown value in proofs/\$name\.lean"):
            self.faults('lean "proofs/$name.lean"\n')


if __name__ == "__main__":
    unittest.main()
