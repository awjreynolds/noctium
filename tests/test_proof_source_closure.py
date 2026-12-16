"""Exercise local Lean replay scheduling with disposable compiler stand-ins."""

import hashlib
import os
from pathlib import Path
import subprocess
import tempfile
import unittest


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

    def test_invalid_jobs_fail_before_build(self):
        for jobs in ("", "0", "5", "two", "-1", "1.5"):
            with self.subTest(jobs=jobs):
                self.assertNotEqual(self.replay(jobs).returncode, 0)
                self.assertFalse((self.base / "lake.called").exists())

    def test_failure_waits_for_running_sibling_and_stops_dependants(self):
        result = self.replay("2", "failure")
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("fixture compiler failure", result.stdout + result.stderr)
        self.assertTrue((self.base / "joined").is_file())
        self.assertNotIn("Final", (self.base / "started").read_text())

    def test_stale_target_rejected(self):
        output = self.scratch / "oleans/examples/Base.olean"
        output.parent.mkdir(parents=True)
        output.write_text("old")
        self.assertNotEqual(self.replay("2").returncode, 0)
        self.assertEqual(output.read_text(), "old")

    def test_changed_source_is_rejected(self):
        self.assertNotEqual(self.replay("2", "changed").returncode, 0)

    def test_implicit_lake_root_checked_before_first_local_module(self):
        result = self.replay("4", "changed_root")
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("proof source changed during replay: Noctium/Cli.lean", result.stderr)
        self.assertFalse((self.base / "started").exists())

    def test_missing_proof_root_rejected(self):
        result = self.replay(roots=())
        self.assertNotEqual(result.returncode, 0)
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
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("cyclic mint import", result.stderr)
        self.assertFalse((self.base / "lake.called").exists())

    def test_missing_output(self):
        self.assert_invalid_output("missing")

    def test_empty_output(self):
        self.assert_invalid_output("empty")

    def test_linked_output(self):
        self.assert_invalid_output("linked")

    def assert_invalid_output(self, mode):
        self.assertNotEqual(self.replay("2", mode).returncode, 0)
        self.assertNotIn("Final", (self.base / "started").read_text())


if __name__ == "__main__":
    unittest.main()
