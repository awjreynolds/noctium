"""Integration checks for the reviewed local Pair deployment bundles."""
import json
import os
from pathlib import Path
import runpy
import shutil
import subprocess
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
OFFLINE = runpy.run_path(str(ROOT / "scripts/proving_parameters.py"))["offline_environment"]
BUILDER = runpy.run_path(str(ROOT / "scripts/proofs/build-sdk-pair-deployments.py"))
OPERATIONS = (
    "TypedWitness.PairWitness.claim",
    "TypedWitness.PairCallArguments.claim",
    "TypedWitness.PairCaller.forward",
)


class PairDeployments(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        names = ("NOCTIUM_PAIR_DEPLOYMENT_REGISTRY", "NOCTIUM_PAIR_DEPLOYMENT_ARTIFACTS",
                 "NOCTIUM_PAIR_DEPLOYMENT_CONFIG", "CARGO_TARGET_DIR")
        if not all(os.environ.get(name) for name in names):
            raise unittest.SkipTest("set Pair deployment paths and source scripts/noctium-dev-env.sh")
        cls.registry, cls.artifacts, cls.config, target = (Path(os.environ[name]) for name in names)
        cls.cli = target / "debug/noctium-bundle"

    def test_authenticate_exact_operation_payloads(self):
        config = json.loads(self.config.read_bytes())
        self.assertEqual(set(config), set(OPERATIONS))
        shared, selected = BUILDER["selection"](self.registry, self.artifacts)
        for operation in OPERATIONS:
            with self.subTest(operation=operation):
                self.assertEqual(set(config[operation]), {"bundle", "manifestSha256"})
                bundle = Path(config[operation]["bundle"])
                pin = config[operation]["manifestSha256"]
                self.assertTrue(bundle.is_absolute())
                subprocess.run([self.cli, "verify", bundle, pin], check=True, capture_output=True, env=OFFLINE())
                manifest = json.loads((bundle / "manifest.json").read_bytes())
                entries = {entry["role"]: entry for entry in manifest["entries"]}
                parts = [*shared, *selected[operation]]
                self.assertEqual(set(entries), {role for role, _, _ in parts} | {"proverKey", "verifierKey", "toolchain"})
                for role, name, raw in parts:
                    self.assertEqual(entries[role]["name"], name)
                    self.assertEqual((bundle / entries[role]["path"]).read_bytes(), raw)

    def test_registry_change_refused(self):
        with tempfile.TemporaryDirectory() as tmp:
            changed = Path(tmp) / "registry.json"
            changed.write_bytes(self.registry.read_bytes() + b"\n")
            with self.assertRaisesRegex(ValueError, "unexpected SHA-256 for registry.json"):
                BUILDER["selection"](changed, self.artifacts)

    def test_registry_artifact_change_refused(self):
        targets = [
            "TypedWitness.PairWitness.claim.zkir",
            "TypedWitness.PairCallArguments.claim.witness.control.json",
            "bindings/typescript/TypedWitness.PairCaller.forward.ts",
        ]
        for target in targets:
            with self.subTest(target=target), tempfile.TemporaryDirectory() as tmp:
                copy = Path(tmp) / "artifacts"
                shutil.copytree(self.artifacts, copy)
                file = copy / target
                file.write_bytes(file.read_bytes() + b"\n")
                with self.assertRaisesRegex(ValueError, "registry artifact mismatch"):
                    BUILDER["selection"](self.registry, copy)

    def test_crossed_verifier_refused(self):
        config = json.loads(self.config.read_bytes())
        left, right = (config[operation] for operation in OPERATIONS[:2])
        key = Path("keys/entrypoint.verifier")
        right_key = (Path(right["bundle"]) / key).read_bytes()
        with tempfile.TemporaryDirectory() as tmp:
            copy = Path(tmp).resolve() / "bundle"
            shutil.copytree(left["bundle"], copy)
            self.assertNotEqual((copy / key).read_bytes(), right_key)
            (copy / key).write_bytes(right_key)
            result = subprocess.run([self.cli, "verify", copy, left["manifestSha256"]], capture_output=True)
            self.assertNotEqual(result.returncode, 0)
            self.assertIn(b"digest_mismatch", result.stdout + result.stderr)


if __name__ == "__main__":
    unittest.main()
