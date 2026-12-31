"""Check the seed commands and the build passed to each part of random-contracts."""

from contextlib import redirect_stdout
import io
import os
from pathlib import Path
import shlex
import subprocess
import sys
from tempfile import TemporaryDirectory
import unittest
from unittest import mock

from test_long_checks import COMMIT, checks

EVERY_PULL_REQUEST = True


class RandomBuild(unittest.TestCase):
    def test_random_seed_commands(self):
        suite = "random-contracts"
        self.assertEqual(checks.parts_of(suite), 4)
        old = [seed for start in range(1001, 3401, 200) for seed in range(start, start + 200)]
        new = []
        for part in range(1, 5):
            first, count = checks.seeds_of(part)
            self.assertEqual(count, (598, 628, 613, 561)[part - 1])
            self.assertEqual(checks.commands_of(suite, part), [
                f"python3 -B scripts/random-contracts.py --seed {first} --count {count} --jobs 4 --report {checks.SEED_REPORT}"])
            new.extend(range(first, first + count))
        self.assertEqual(new, old)

    def test_random_builder(self):
        directory = TemporaryDirectory()
        self.addCleanup(directory.cleanup)
        self.folder = Path(directory.name)
        self.addCleanup(os.chdir, os.getcwd())
        os.chdir(self.folder)
        paths = [Path(name) for name in (
            ".lake/build/lib/libnoctium_Noctium.so", ".lake/build/lib/lean/Noctium.olean",
            "runtime/target/debug/noctium-replay", "build/experiments/random-contracts/stamp",
            "build/experiments/random-contracts/oleans/tests/RandomContracts/Main.olean")]
        for path in paths:
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(path.name)
        paths[2].chmod(0o755)
        env = {"RUNNER_TEMP": str(self.folder), "GITHUB_RUN_ID": "42", "GITHUB_OUTPUT": "output"}
        run = subprocess.run
        calls = []

        def build(command, **kwargs):
            if command[0] == "tar":
                return run(command, **kwargs)
            calls.append(command)

        with (mock.patch.dict(os.environ, env), mock.patch.object(checks, "environment", return_value={}),
              mock.patch.object(checks, "git", return_value=mock.Mock(stdout=COMMIT)),
              mock.patch.object(subprocess, "run", side_effect=build),
              mock.patch.object(sys, "argv", ["", "prepare-lean", COMMIT, "random-contracts"])):
            checks.main()
        self.assertEqual(calls, [shlex.split(command) for command in (
            "lake build noctium Noctium:shared", checks.JUDGE, checks.GENERATOR)])
        for path in paths:
            path.unlink()
        digest = Path("output").read_text().strip().removeprefix("digest=")
        Path("lean-build").mkdir()
        Path("lean.tar.zst").rename("lean-build/lean.tar.zst")
        env["LEAN_BUILD_DIGEST"] = digest
        args = mock.Mock(suite="random-contracts", part=1, out=self.folder / "result")
        with (mock.patch.dict(os.environ, env), mock.patch.object(checks, "environment", return_value={}),
              mock.patch.object(checks, "git", return_value=mock.Mock(stdout=COMMIT)),
              mock.patch.object(checks, "execute", return_value=(0, 1)) as execute, redirect_stdout(io.StringIO())):
            self.assertEqual(checks.run(args), 0)
        execute.assert_called_once()
        for path in paths:
            self.assertEqual(path.read_text(), path.name)
        self.assertTrue(os.access(paths[2], os.X_OK))


if __name__ == "__main__":
    unittest.main()
