"""Check the private caller bundle and its input pins."""
from argparse import Namespace
import json
import os
from pathlib import Path
import runpy
import shutil
import subprocess
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
BUILDER = runpy.run_path(str(ROOT / "scripts/proofs/build-private-pair-caller.py"))
OPERATION = "TypedWitness.PairPrivateCaller.forward"


class PrivateCallerBundle(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        names = ("NOCTIUM_PRIVATE_CALLER_ARTIFACTS", "NOCTIUM_PRIVATE_CALLER_CONFIG",
                 "CARGO_TARGET_DIR", "NOCTIUM_CHECKOUT")
        if not all(os.environ.get(name) for name in names):
            raise unittest.SkipTest("set private caller paths and source scripts/noctium-dev-env.sh")
        cls.artifacts, cls.config, target, cls.checkout = (Path(os.environ[name]) for name in names)
        cls.cli = target / "debug/noctium-bundle"

    def test_authenticate_exact_private_caller_payloads(self):
        config = json.loads(self.config.read_bytes())
        self.assertEqual(set(config), {OPERATION})
        self.assertEqual(set(config[OPERATION]), {"bundle", "manifestSha256"})
        bundle = Path(config[OPERATION]["bundle"])
        self.assertTrue(bundle.is_absolute())
        subprocess.run([self.cli, "verify", bundle, config[OPERATION]["manifestSha256"]],
                       check=True, capture_output=True)
        manifest = json.loads((bundle / "manifest.json").read_bytes())
        entries = {(entry["role"], entry["name"]): entry for entry in manifest["entries"]}
        parts = BUILDER["selection"](self.artifacts)
        self.assertEqual(set(entries), {(role, name) for role, name, _ in parts} | {
            ("proverKey", "entrypoint.prover"),
            ("verifierKey", "entrypoint.verifier"),
            ("toolchain", "native-zkir.json"),
        })
        for role, name, raw in parts:
            self.assertEqual((bundle / entries[role, name]["path"]).read_bytes(), raw)
        plan_path = entries["plan", OPERATION + ".impact.json"]["path"]
        plan = json.loads((bundle / plan_path).read_bytes())
        self.assertEqual(plan["state"], [{"kind": {"cell": "Bytes<32>"}, "name": "route"}])
        self.assertEqual(plan["operations"][1], {"op": "index", "pushPath": False, "slot": 0})
        self.assertEqual(plan["operations"][-1]["op"], "claimcontractcall")
        self.assertEqual(plan["operations"][-1]["address"], {"name": "target", "tag": "reference"})

    def test_refuse_changed_sources_and_shared_inputs(self):
        paths = ("tests/PairPrivateCaller.lean", "tests/WitnessSource.lean",
                 "profiles/midnight-ledger-9-zkir-3.2.1-target.json",
                 "runtime/include/noctium_runtime.h", "tests/deployment57-public/ledger.params")
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            for name in paths:
                destination = root / name
                destination.parent.mkdir(parents=True, exist_ok=True)
                shutil.copyfile(ROOT / name, destination)
            for name in paths:
                with self.subTest(input=name):
                    source = root / name
                    original = source.read_bytes()
                    source.write_bytes(original + b"\n")
                    try:
                        with self.assertRaisesRegex(ValueError, f"unexpected SHA-256 for {source.name}"):
                            BUILDER["selection"](self.artifacts, root)
                    finally:
                        source.write_bytes(original)

    def test_refuse_changed_operation_artifacts(self):
        names = ("noctium.json", *(OPERATION + suffix for suffix in (
            ".zkir", ".impact.json", ".witness.json", ".witness.control.json")))
        with tempfile.TemporaryDirectory() as tmp:
            artifacts = Path(tmp) / "artifacts"
            shutil.copytree(self.artifacts, artifacts)
            for name in names:
                with self.subTest(artifact=name):
                    path = artifacts / name
                    original = path.read_bytes()
                    path.write_bytes(original + b"\n")
                    try:
                        with self.assertRaisesRegex(ValueError, f"unexpected SHA-256 for {path.name}"):
                            BUILDER["selection"](artifacts)
                    finally:
                        path.write_bytes(original)

    def test_refuse_changed_proving_parameters(self):
        parameter = "bls_midnight_2p8"
        original = self.checkout / "build/verified-params/ledger-9-zkir-321" / parameter
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / parameter).write_bytes(original.read_bytes() + b"\n")
            args = Namespace(
                artifacts=self.artifacts,
                parameters=root,
                zkir=self.checkout / "build/experiments/1608-zkir/bin/zkir",
                bundle_cli=self.cli,
                compiler_revision="1" * 40,
                output=root / "output",
            )
            with self.assertRaisesRegex(ValueError, f"unexpected SHA-256 for {parameter}"):
                BUILDER["build"](args)
            self.assertFalse(args.output.exists())


if __name__ == "__main__":
    unittest.main()
