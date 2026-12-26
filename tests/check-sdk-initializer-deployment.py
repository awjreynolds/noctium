#!/usr/bin/env python3
"""Exercise the SDK constructor deployment join on copies of real replay inputs."""
import argparse
from pathlib import Path
import runpy
import shutil
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
CHECK = runpy.run_path(str(ROOT / "scripts/proofs/check-sdk-initializer-deployment.py"))


class ConstructorDeployment(unittest.TestCase):
    inputs = ()

    def setUp(self):
        scratch = tempfile.TemporaryDirectory()
        self.addCleanup(scratch.cleanup)
        root = Path(scratch.name)
        registry, artifacts, frames, actions = self.inputs
        self.registry = root / "sdk-registry.json"
        self.artifacts = root / "ctor"
        self.frames = root / "frames.ndjson"
        self.actions = root / "actions"
        shutil.copyfile(registry, self.registry)
        shutil.copytree(artifacts, self.artifacts)
        shutil.copyfile(frames, self.frames)
        shutil.copytree(actions, self.actions)

    def report(self):
        return CHECK["report"](self.registry, self.artifacts, self.frames, self.actions)

    def test_real_replay(self):
        result = self.report()
        self.assertIs(result["releaseCredit"], False)
        self.assertEqual(result["typescriptFrames"]["rows"], 65536)
        self.assertEqual(result["taggedDeployActions"]["addressCorpusSha256"], CHECK["ADDRESS_CORPUS"])
        self.assertEqual([row["seedValue"] for row in result["taggedDeployActions"]["cases"]],
                         ["0", "19", "65535"])

    def test_report_names_the_test_that_the_replay_runs(self):
        replay = ROOT / "scripts/proofs/check-sdk-initializer-deployment.sh"
        self.assertIn(f"test_name={CHECK['REPLAY_TEST']}", replay.read_text().splitlines())

    def test_changed_registry(self):
        self.registry.write_bytes(self.registry.read_bytes() + b"\n")
        with self.assertRaisesRegex(ValueError, "registry pin mismatch"):
            self.report()

    def test_stale_plan(self):
        plan = self.artifacts / "ConstructorPreflight.inspect.impact.json"
        raw = plan.read_bytes()
        self.assertIn(b'"observedAmount"', raw)
        plan.write_bytes(raw.replace(b'"observedAmount"', b'"staleObservedAmount"'))
        with self.assertRaisesRegex(ValueError, r"artifact mismatch: .*\.impact\.json"):
            self.report()

    def test_mutated_frame(self):
        raw = self.frames.read_bytes()
        self.assertIn(b'"seedValue":"19"', raw)
        self.frames.write_bytes(raw.replace(b'"seedValue":"19"', b'"seedValue":"18"', 1))
        with self.assertRaisesRegex(ValueError, "frame for seed 19"):
            self.report()

    def test_changed_deployment_bytes(self):
        deployment = self.actions / "19.deploy.bin"
        raw = deployment.read_bytes()
        deployment.write_bytes(raw[:-1] + bytes([raw[-1] ^ 1]))
        with self.assertRaisesRegex(ValueError, "address corpus mismatch"):
            self.report()

    def test_crossed_deployment_bytes(self):
        zero = self.actions / "0.deploy.bin"
        other = self.actions / "19.deploy.bin"
        raw = zero.read_bytes()
        zero.write_bytes(other.read_bytes())
        other.write_bytes(raw)
        with self.assertRaisesRegex(ValueError, "address corpus mismatch"):
            self.report()

    def test_missing_deployment(self):
        (self.actions / "65535.deploy.bin").unlink()
        with self.assertRaisesRegex(ValueError, "file inventory mismatch"):
            self.report()


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    for name in ("registry", "artifacts", "frames", "actions"):
        parser.add_argument(name, type=Path)
    args = parser.parse_args()
    ConstructorDeployment.inputs = (args.registry, args.artifacts, args.frames, args.actions)
    unittest.main(argv=[__file__])
