"""Exercise the maintenance builder with offline tool and artifact fixtures."""

from contextlib import redirect_stdout
import hashlib
import io
import json
import os
from pathlib import Path
import runpy
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch


SCRIPT = Path(__file__).resolve().parents[1] / "scripts/proofs/build-verifier-maintenance-bundles.py"
MAIN = runpy.run_path(str(SCRIPT))["main"]
BUNDLES = {
    "prior": ("prior", "updateValue"),
    "replacement": ("replacement", "updateValue"),
    "sibling": ("replacement", "readValue"),
}


def sha256(data):
    return hashlib.sha256(data).hexdigest()


class VerifierMaintenanceBundleTests(unittest.TestCase):
    def setUp(self):
        self.root = Path(self.enterContext(tempfile.TemporaryDirectory())).resolve()
        self.destination = self.root / "output"
        self.scratch = self.root / "build/experiments/bb11/maintenance-bundles"
        self.cache = self.root / "cache"
        self.abi = b"historical ABI\n"
        self.verified = []
        self.assembled_role_hashes = {}
        self.different_key = None
        self.rejected_bundle = None
        self.revision = "revision-under-test"

        source = {"repository": "local fixture", "revision": "fixture revision"}
        self.profile = Path("profiles/midnight-ledger-9-zkir-3.2.1-target.json")
        self.toolchain = self.cache / "build/experiments/1608-zkir"
        self.zkir = self.toolchain / "bin/zkir"
        self.assembler = self.root / "cargo/debug/noctium-bundle"
        self.noctium = Path(".lake/build/bin/noctium")
        self.parameters = self.cache / "build/verified-params/ledger-9-zkir-321/bls_midnight_2p6"
        self.write(self.profile, json.dumps({"nativeSource": source, "zkir": "3.2.1"}).encode())
        self.write(self.zkir, b"zkir binary")
        self.write(
            self.toolchain / "build-manifest.json",
            json.dumps({
                **source,
                "requestedVersion": "3.2.1",
                "version": "zkir 3.2.1",
                "binarySha256": sha256(b"zkir binary"),
            }).encode(),
        )
        self.write(self.assembler, b"assembler binary")
        self.write(self.noctium, b"noctium binary")
        self.write(self.parameters, b"K6 fixture")
        self.write("tests/deployment57-public/ledger.params", b"ledger parameters")
        self.write("tests/fixtures/caller-artifact/native-zkir.json", b"native toolchain")
        common_hashes = {
            "profile": sha256((self.root / self.profile).read_bytes()),
            "ledgerParameters": sha256(b"ledger parameters"),
            "toolchain": sha256(b"native toolchain"),
            "abi": sha256(self.abi),
        }

        self.artifacts = {}
        self.recorded_bundles = {}
        for name, (side, entrypoint) in BUNDLES.items():
            self.write(self.source_path(side), side.encode())
            self.artifacts[name] = {
                "source": side.encode(),
                "circuit": f"{side} {entrypoint} circuit".encode(),
                "plan": f"{side} {entrypoint} plan".encode(),
                "metadata": f"{side} metadata".encode(),
                "proverKey": f"{name} prover".encode(),
                "verifierKey": f"{name} verifier".encode(),
            }
            self.recorded_bundles[name] = {
                "roleHashes": {
                    **common_hashes,
                    **{role: sha256(data) for role, data in self.artifacts[name].items()},
                },
                "currentManifest": sha256(name.encode()),
            }
        self.write_record()

    def write(self, path, data):
        path = self.root / path
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(data)

    def write_record(self):
        record = {
            "investigationBase": self.revision,
            "parametersSha256": {"bls_midnight_2p6": sha256(b"K6 fixture")},
            "bundles": self.recorded_bundles,
        }
        self.write("docs/compatibility/native-observations.json",
                   json.dumps({"suites": {"maintenance": record}}).encode())

    def source_path(self, side):
        return Path("tests/verifier-maintenance") / side / "VerifierMaintenance.lean"

    def emit_artifacts(self, side, output):
        for name, (source_side, entrypoint) in BUNDLES.items():
            if source_side == side:
                data = self.artifacts[name]
                self.write(output / f"VerifierMaintenance.{entrypoint}.zkir", data["circuit"])
                self.write(output / f"VerifierMaintenance.{entrypoint}.impact.json", data["plan"])
                self.write(output / "noctium.json", data["metadata"])

    def assemble(self, recipe, bundle):
        side, entrypoint = BUNDLES[bundle.name]
        names = {
            "source": str(self.source_path(side)),
            "profile": "target.json",
            "ledgerParameters": "ledger.params",
            "toolchain": "native-zkir.json",
            "abi": "noctium_runtime.h",
            "metadata": "noctium.json",
            "circuit": f"VerifierMaintenance.{entrypoint}.zkir",
            "plan": f"VerifierMaintenance.{entrypoint}.impact.json",
            "proverKey": "entrypoint.prover",
            "verifierKey": "entrypoint.verifier",
        }

        recipe = json.loads(recipe.read_text())
        self.assertEqual(recipe["schemaVersion"], 1)
        self.assertEqual(recipe["compilerRevision"], self.revision)
        self.assertEqual(len(recipe["files"]), len(names))
        self.assertEqual({item["role"]: item["name"] for item in recipe["files"]}, names)
        role_hashes = {}
        for item in recipe["files"]:
            path = Path(item["input"])
            self.assertTrue(path.is_absolute())
            role_hashes[item["role"]] = sha256(path.read_bytes())
        self.assembled_role_hashes[bundle.name] = role_hashes

        self.write(bundle / "manifest.json", bundle.name.encode())
        return json.dumps({"manifestSha256": sha256(bundle.name.encode())})

    def run_tool(self, args, *, env, text, capture_output):
        stdout = ""
        command = args[0]
        if command == "lake":
            self.assertEqual(args[1:4], ("env", str(self.noctium), "compile"))
            self.assertEqual(args[5:-1], ("--target", str(self.profile), "--emit", "ledger", "--output"))
            self.emit_artifacts(Path(args[4]).parent.name, Path(args[-1]))
        elif command == str(self.zkir) and args[1:] == ("--version",):
            stdout = "zkir 3.2.1\n"
        elif command == str(self.zkir) and args[1] == "compile":
            circuit, prover, verifier = map(Path, args[2:])
            data = self.artifacts[verifier.stem]
            self.assertEqual(circuit.read_bytes(), data["circuit"])
            params = Path(env["MIDNIGHT_PP"])
            self.assertEqual((params / self.parameters.name).read_bytes(), self.parameters.read_bytes())
            self.write(prover, data["proverKey"])
            self.write(verifier, b"changed verifier" if verifier.stem == self.different_key else data["verifierKey"])
        elif command == str(self.assembler) and args[1] == "assemble":
            stdout = self.assemble(Path(args[2]), Path(args[3]))
        elif command == str(self.assembler) and args[1] == "verify":
            bundle = Path(args[2])
            self.assertFalse(self.destination.exists())
            self.assertEqual(args[3], sha256((bundle / "manifest.json").read_bytes()))
            if bundle.name == self.rejected_bundle:
                return subprocess.CompletedProcess(args, 1, "", "fixture verification failure")
            self.verified.append(bundle.name)
        else:
            self.fail(f"unexpected tool invocation {args}")
        return subprocess.CompletedProcess(args, 0, stdout, "")

    def build(self):
        old_cwd = Path.cwd()
        stdout = io.StringIO()
        with (
            patch.dict(os.environ, NOCTIUM_CHECKOUT=str(self.cache), CARGO_TARGET_DIR=str(self.assembler.parents[1])),
            patch.object(sys, "argv", [str(SCRIPT), str(self.destination)]),
            patch.object(subprocess, "run", side_effect=self.run_tool),
            patch.object(subprocess, "check_output", return_value=self.abi) as git,
            redirect_stdout(stdout),
        ):
            try:
                os.chdir(self.root)
                MAIN()
            finally:
                os.chdir(old_cwd)
        git.assert_called_once_with(["git", "show", f"{self.revision}:runtime/include/noctium_runtime.h"])
        return dict(line.split("=", 1) for line in stdout.getvalue().splitlines())

    def assert_no_bundles_published(self):
        self.assertFalse(self.destination.exists())
        self.assertEqual(list(self.scratch.glob("run-*")), [])

    def test_rebuilds_and_verifies_all_three_bundles_before_publication(self):
        variables = self.build()
        self.assertEqual(Path(variables["NOCTIUM_VERIFIER_MAINTENANCE_BUNDLES"]), self.destination)
        self.assertEqual(Path(variables["MIDNIGHT_PP"]), self.parameters.parent)
        self.assertEqual(json.loads(variables["NOCTIUM_VERIFIER_MAINTENANCE_PINS"].strip("'")),
                         {name: bundle["currentManifest"] for name, bundle in self.recorded_bundles.items()})
        self.assertEqual(self.verified, list(BUNDLES))
        self.assertEqual(self.assembled_role_hashes,
                         {name: bundle["roleHashes"] for name, bundle in self.recorded_bundles.items()})
        self.assertEqual({path.name for path in self.destination.iterdir()}, set(BUNDLES))
        for name in BUNDLES:
            self.assertEqual((self.destination / name / "manifest.json").read_bytes(), name.encode())
        self.assertEqual(list(self.scratch.glob("run-*")), [])

    def test_rejects_changed_k6_parameters(self):
        self.write(self.parameters, b"changed parameters")
        with self.assertRaisesRegex(SystemExit, "changed K6 parameters"):
            self.build()
        self.assert_no_bundles_published()

    def test_rejects_changed_replacement_verifier(self):
        self.different_key = "replacement"
        with self.assertRaisesRegex(SystemExit, "changed replacement verifier"):
            self.build()
        self.assertEqual(self.verified, ["prior"])
        self.assert_no_bundles_published()

    def test_rejects_manifest_pin_mismatch(self):
        self.recorded_bundles["sibling"]["currentManifest"] = "0" * 64
        self.write_record()
        with self.assertRaisesRegex(SystemExit, "changed sibling manifest"):
            self.build()
        self.assertEqual(self.verified, ["prior", "replacement"])
        self.assert_no_bundles_published()

    def test_assembler_verification_failure_leaves_no_published_bundles(self):
        self.rejected_bundle = "sibling"
        with self.assertRaisesRegex(SystemExit, "fixture verification failure"):
            self.build()
        self.assertEqual(self.verified, ["prior", "replacement"])
        self.assert_no_bundles_published()


if __name__ == "__main__":
    unittest.main()
