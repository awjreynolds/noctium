"""Check the seed commands and the build passed to each part of random-contracts."""

from contextlib import redirect_stdout
import io
import json
import os
from pathlib import Path
import shlex
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory
import unittest
from unittest import mock

from test_long_checks import COMMIT, checks, loaded, part_files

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


class FreshSeeds(unittest.TestCase):
    def setUp(self):
        directory = TemporaryDirectory()
        self.addCleanup(directory.cleanup)
        self.results = Path(directory.name) / "results"

    def folder(self, suite, part):
        return self.results / checks.artifact(suite, part)

    def test_first_seed_reaches_plan_part_and_join(self):
        for job, field, value in (("plan", "id", "plan"), ("part", "name", "Run the part"),
                                  ("join", "name", "Join the results")):
            step, = [s for s in loaded()["jobs"][job]["steps"] if s.get(field) == value]
            self.assertEqual(step["env"]["FIRST_SEED"], "${{ inputs.first_seed }}")

    @mock.patch.dict(os.environ, FIRST_SEED="90001", RUNNER_TEMP=".", GITHUB_RUN_ID="1",
                     LEAN_BUILD_DIGEST="digest")
    def test_fresh_batches_continue_after_failure_and_discard_stale_reports(self):
        report = self.results.parent / "report.json"

        def execute(command, env):
            start = int(command.split("--seed ")[1].split()[0])
            if start == 90501:
                return 2, 1
            counts = dict.fromkeys(checks.COUNTS, 0)
            failed = {"r90002": ["private result"]} if start == 90001 else {}
            report.write_text(json.dumps({
                **counts, "compiled": 500, "contracts": 500, "compilerRefusals": {},
                "names": [f"r{n}" for n in range(start, start + 500)], "failed": failed,
            }))
            return int(bool(failed)), 1

        args = mock.Mock(suite="random-contracts", part=1, out=self.results)
        said = io.StringIO()
        with (mock.patch.object(checks, "SEED_REPORT", str(report)),
              mock.patch.object(checks, "restore_build"), mock.patch.object(checks, "link_results"),
              mock.patch.object(checks, "environment", return_value={}),
              mock.patch.object(checks, "execute", execute), redirect_stdout(said)):
            self.assertEqual(checks.run(args), 1)
        _, details = checks.read_part(self.results)
        self.assertEqual(details["counts"]["contracts"], 4500)
        self.assertEqual(details["judged"][-1], 95000)
        self.assertIn("unjudged: 90501-91000", said.getvalue())
        self.assertIn("90002", details["failing"])
        self.assertNotIn("private result", json.dumps(details) + said.getvalue())

    @mock.patch.dict(os.environ, FIRST_SEED="90001")
    def test_fresh_overlap_even_when_the_plan_agrees(self):
        suite = "random-contracts"
        original = checks.seeds_of

        def overlap(part):
            first, count = original(part)
            return first - int(part == 2), count

        with mock.patch.object(checks, "seeds_of", overlap):
            for part in range(1, 9):
                result, details = part_files(suite, part)
                first, count = details["seeds"]
                details["judged"] = list(range(first, first + count))
                checks.write(self.folder(suite, part), result, details)
            self.assertIn("seeds in multiple parts: 95000", checks.joined(COMMIT, suite, self.results, "success")[1])
            self.assertIn("unjudged: 100000", checks.joined(COMMIT, suite, self.results, "success")[1])

    def test_fresh_limits(self):
        for seed in ("3400", "-1", "1; false", "999999999999999999999"):
            with mock.patch.dict(os.environ, FIRST_SEED=seed), self.assertRaisesRegex(SystemExit, "first_seed must be"):
                checks.machines_of("random-contracts")
        with mock.patch.dict(os.environ, FIRST_SEED="90001"):
            self.assertEqual(checks.machines_of("random-contracts"), 8)
            self.assertEqual(checks.seeds_of(8), (125001, 5000))
            self.assertIn("--seed 129501 --count 500", checks.commands_of("random-contracts", 8)[-1])

    @mock.patch.dict(os.environ, FIRST_SEED="90001")
    def test_fresh_verdicts(self):
        suite = "random-contracts"
        for part in range(1, 9):
            result, details = part_files(suite, part)
            first, count = details["seeds"]
            details["judged"] = list(range(first, first + count))
            checks.write(self.folder(suite, part), result, details)

        def summary(code):
            said = io.StringIO()
            with redirect_stdout(said):
                self.assertEqual(checks.join(mock.Mock(commit=COMMIT, suite=suite,
                                 results=self.results, outcome="success")), code)
            return said.getvalue()

        self.assertIn("40000 judged", summary(0))
        self.assertIn("next first seed: 130001", summary(0))
        details["judged"][0] -= 1
        checks.write(self.folder(suite, 8), result, details)
        self.assertIn("unjudged: 125001", summary(1))
        details["judged"][0] += 1
        details["judged"].append(125001)
        checks.write(self.folder(suite, 8), result, details)
        self.assertIn("duplicate", summary(1))
        details["judged"].pop()
        report = {**details["counts"], "compilerRefusals": {"refusal": 2},
                  "failed": {"r125002": ["secret contract"]}}
        details["counts"], details["failing"] = checks.seed_results(report)
        checks.write(self.folder(suite, 8), result, details)
        text = summary(1)
        self.assertIn("125002", text)
        self.assertIn(checks.digest("secret contract"), text)
        self.assertNotIn("secret contract", text)
        self.assertIn("40000 judged", text)
        shutil.rmtree(self.folder(suite, 1))
        self.assertIn("unjudged: 90001-95000", summary(1))
        self.assertIn("35000 judged", summary(1))


if __name__ == "__main__":
    unittest.main()
