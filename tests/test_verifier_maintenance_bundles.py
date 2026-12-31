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
from types import SimpleNamespace
import unittest
from unittest.mock import Mock, patch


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
        self.abi = b"ABI of the checkout\n"
        self.verified = []
        self.assembled_role_hashes = {}
        self.different_key = None
        self.rejected_bundle = None
        self.refused_side = None
        self.compiler = "c" * 64

        source = {"repository": "local fixture", "revision": "fixture revision"}
        self.profile = Path("profiles/midnight-ledger-10-zkir-4.0.0-rc.2-target.json")
        self.toolchain = self.cache / "build/zkir"
        self.zkir = self.toolchain / "bin/zkir"
        self.assembler = self.root / "cargo/debug/noctium-bundle"
        self.noctium = Path(".lake/build/bin/noctium")
        self.parameters = self.cache / "build/verified-params/bls_midnight_2p9"
        self.write(self.profile, json.dumps({"nativeSource": source, "zkir": "4.0.0-rc.2"}).encode())
        self.write(self.zkir, b"zkir binary")
        self.write(
            self.toolchain / "build-manifest.json",
            json.dumps({
                **source,
                "requestedVersion": "4.0.0-rc.2",
                "version": "zkir 4.0.0-rc.2",
                "binarySha256": sha256(b"zkir binary"),
            }).encode(),
        )
        self.write(self.assembler, b"assembler binary")
        self.write(self.noctium, b"noctium binary")
        self.header = self.root / "runtime/include/noctium_native.h"
        self.write(self.header, self.abi)
        self.write(self.parameters, b"proof parameters")
        self.write("tests/fixtures/caller-artifact/native-zkir.json", b"native toolchain")
        common_hashes = {
            "profile": sha256((self.root / self.profile).read_bytes()),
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
            "toolchain": "native-zkir.json",
            "abi": "noctium_native.h",
            "metadata": "noctium.json",
            "circuit": f"VerifierMaintenance.{entrypoint}.zkir",
            "plan": f"VerifierMaintenance.{entrypoint}.impact.json",
        }

        recipe = json.loads(recipe.read_text())
        self.assertEqual((recipe["schemaVersion"], recipe["compilerDigest"]), (2, self.compiler))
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
            side = Path(args[4]).parent.name
            if side == self.refused_side:
                return subprocess.CompletedProcess(args, 1, f"{args[4]}:5:1: type mismatch\n", "")
            self.emit_artifacts(side, Path(args[-1]))
        elif command == str(self.zkir) and args[1:] == ("--version",):
            stdout = "zkir 4.0.0-rc.2\n"
        elif command == str(self.zkir) and args[1] == "compile":
            circuit, prover, verifier = map(Path, args[2:])
            data = self.artifacts[verifier.stem]
            self.assertEqual(circuit.read_bytes(), data["circuit"])
            params = Path(env["MIDNIGHT_PP"])
            self.assertEqual((params / self.parameters.name).read_bytes(), self.parameters.read_bytes())
            self.write(prover, data["proverKey"])
            self.write(verifier, b"changed verifier" if verifier.stem == self.different_key else data["verifierKey"])
        elif command == str(self.assembler) and args[1] == "assemble":
            self.assertTrue((Path(env["MIDNIGHT_PP"]) / self.parameters.name).is_file())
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

    def build(self, *options):
        old_cwd = Path.cwd()
        stdout = io.StringIO()
        identify = Mock(return_value=SimpleNamespace(digest=self.compiler, header=self.header))
        with (
            patch.dict(MAIN.__globals__, committed_compiler=identify,
                       SRS={9: sha256(b"proof parameters")}),
            patch.dict(os.environ, NOCTIUM_CHECKOUT=str(self.cache), CARGO_TARGET_DIR=str(self.assembler.parents[1])),
            patch.object(sys, "argv", [str(SCRIPT), *options, str(self.destination)]),
            patch.object(subprocess, "run", side_effect=self.run_tool),
            redirect_stdout(stdout),
        ):
            try:
                os.chdir(self.root)
                MAIN()
            finally:
                os.chdir(old_cwd)
        identify.assert_called_once_with(
            self.root, "tests/verifier-maintenance", self.profile,
            Path("tests/fixtures/caller-artifact/native-zkir.json"))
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
                         {name: {role: value for role, value in bundle["roleHashes"].items()
                                 if role not in ("proverKey", "verifierKey")}
                          for name, bundle in self.recorded_bundles.items()})
        self.assertEqual({path.name for path in self.destination.iterdir()}, set(BUNDLES))
        for name in BUNDLES:
            self.assertEqual((self.destination / name / "manifest.json").read_bytes(), name.encode())
        self.assertEqual(list(self.scratch.glob("run-*")), [])

    def test_other_arguments_than_one_directory_are_refused(self):
        new = str(self.destination)
        for arguments in ([], ["--current"], ["--typo"], ["--typo", new], [new, "--current"], [new, new],
                          ["--current", "--current", new], ["--current", new, new]):
            with (self.subTest(arguments=arguments), patch.object(sys, "argv", [str(SCRIPT), *arguments]),
                  self.assertRaisesRegex(SystemExit, "^usage: ")):
                MAIN()
        self.assert_no_bundles_published()

    def test_a_refused_source_shows_the_reason_of_the_compiler(self):
        self.refused_side = "replacement"
        with self.assertRaisesRegex(SystemExit, r"VerifierMaintenance\.lean:5:1: type mismatch$"):
            self.build()
        self.assert_no_bundles_published()

    def test_rejects_a_header_other_than_the_recorded_one(self):
        self.write(self.header, b"changed ABI")
        with self.assertRaisesRegex(SystemExit, "changed abi"):
            self.build()
        self.assert_no_bundles_published()

    def test_rejects_changed_proof_parameters(self):
        self.write(self.parameters, b"changed parameters")
        for options in ((), ("--current",)):
            with self.subTest(options=options):
                with self.assertRaisesRegex(SystemExit, "changed proof parameters"):
                    self.build(*options)
                self.assert_no_bundles_published()

    def test_the_current_checkout_needs_no_record_but_every_bundle_is_verified(self):
        for bundle in self.recorded_bundles.values():
            bundle["roleHashes"] = dict.fromkeys(bundle["roleHashes"], "0" * 64)
            bundle["currentManifest"] = "0" * 64
        self.write_record()
        self.rejected_bundle = "sibling"
        with self.assertRaisesRegex(SystemExit, "fixture verification failure"):
            self.build("--current")
        self.assert_no_bundles_published()
        self.rejected_bundle = None
        self.verified.clear()
        variables = self.build("--current")
        self.assertEqual(self.verified, list(BUNDLES))
        self.assertEqual(json.loads(variables["NOCTIUM_VERIFIER_MAINTENANCE_PINS"].strip("'")),
                         {name: sha256(name.encode()) for name in BUNDLES})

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
