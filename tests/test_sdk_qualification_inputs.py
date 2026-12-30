"""Reject missing or changed public inputs before SDK qualification."""
from contextlib import redirect_stderr
from hashlib import sha256
from io import StringIO
import json
import os
import re
from pathlib import Path
import runpy
import tempfile
from types import SimpleNamespace
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
HELPER = runpy.run_path(str(ROOT / "sdk/typescript/test/prepare-qualification.py"))
PARAMETERS = tuple(HELPER["PARAMETERS"])
COMPILER = SimpleNamespace(digest="c" * 64, header=ROOT / "runtime/include/noctium_native.h")


class Preparation(unittest.TestCase):
    def setup_work(self, directory):
        work = Path(directory)
        tools = SimpleNamespace(compiler="compiler", zkir="zkir", bundler="bundler", parameters=work / "public")
        pins = {}
        for name in PARAMETERS:
            path = tools.parameters / name
            path.parent.mkdir(parents=True, exist_ok=True)
            data = name.encode()
            path.write_bytes(data)
            pins[name] = sha256(data).hexdigest()
        return work, tools, pins

    def mock_pins(self, pins, **changes):
        return patch.dict(HELPER["main"].__globals__, PARAMETERS=pins,
                          committed_compiler=lambda *_inputs: COMPILER, **changes)

    def test_refuses_a_compiler_from_outside_the_checkout(self):
        with tempfile.TemporaryDirectory() as directory:
            other = Path(directory) / "noctium"
            other.touch()
            destination = Path(directory) / "prepared"
            arguments = ["prepare", str(destination)]
            for name in ("compiler", "zkir", "bundler", "parameters"):
                arguments += ["--" + name, str(other)]
            with patch.object(HELPER["sys"], "argv", arguments), redirect_stderr(StringIO()) as output:
                self.assertEqual(HELPER["main"](), 2)
            self.assertIn("--compiler must be .lake/build/bin/noctium of this checkout", output.getvalue())
            self.assertFalse(destination.exists())

    def test_requires_the_circuit_funding_and_dust_parameters(self):
        self.assertEqual(PARAMETERS, (
            "bls_midnight_2p9", "bls_midnight_2p12",
            "dust/11/spend.bzkir", "dust/11/spend.prover", "dust/11/spend.verifier"))

    def test_each_parameter_is_required_and_pinned_before_using_tools(self):
        for name in PARAMETERS:
            for missing in (True, False):
                with self.subTest(name=name, missing=missing), tempfile.TemporaryDirectory() as directory:
                    work, tools, pins = self.setup_work(directory)
                    path = tools.parameters / name
                    if missing:
                        path.unlink()
                    else:
                        path.write_bytes(b"altered")
                    with self.mock_pins(pins), patch.object(HELPER["subprocess"], "run") as command:
                        old, new = pins[name], sha256(b"altered").hexdigest()
                        message = f"{path.name}: pinned {old}, found {new}. This is not the published"
                        with self.assertRaisesRegex(FileNotFoundError if missing else ValueError,
                                                    path.name if missing else message):
                            HELPER["stage_scalar"](ROOT, work, tools)
                        command.assert_not_called()

    def test_refuses_nonregular_parameter_without_waiting_for_a_writer(self):
        with tempfile.TemporaryDirectory() as directory:
            fifo = Path(directory) / "public-parameter"
            os.mkfifo(fifo)
            with self.assertRaisesRegex(ValueError, "invalid public parameter"):
                HELPER["parameter"](fifo, "0" * 64)

    def test_refuses_a_changed_circuit_before_key_generation(self):
        with tempfile.TemporaryDirectory() as directory:
            work, tools, pins = self.setup_work(directory)

            def compile_wrong_circuit(args, **kwargs):
                self.assertEqual(args[0], tools.compiler)
                args[-1].mkdir()
                (args[-1] / (HELPER["SCALAR"].name + ".zkir")).write_bytes(b"different circuit")
                return SimpleNamespace(stdout=b"")

            with (
                self.mock_pins(pins),
                patch.object(HELPER["subprocess"], "run", side_effect=compile_wrong_circuit) as command,
                self.assertRaisesRegex(ValueError, re.escape(
                    "changed compiled TypedWitness.ScalarWitness.claim circuit: pinned "
                    f"{HELPER['SCALAR'].circuit_sha}, found {sha256(b'different circuit').hexdigest()}. "
                    "contracts/WitnessSource.lean, the compiler")),
            ):
                HELPER["stage_scalar"](ROOT, work, tools)
            command.assert_called_once()

    def emitted(self):
        name = HELPER["SCALAR"].name
        files = {name + ".zkir": b"circuit", name + ".impact.json": b"plan",
                 name + ".witness.control.json": b"control"}
        scalar = HELPER["SCALAR"]._replace(
            **{pin: sha256(data).hexdigest()
               for pin, data in (("circuit_sha", b"circuit"), ("plan_sha", b"plan"), ("control_sha", b"control"))})
        return files, scalar

    def test_refuses_a_changed_plan_or_control_before_the_bundle(self):
        files, scalar = self.emitted()
        for suffix, role in ((".impact.json", "plan"), (".witness.control.json", "witnessControl")):
            with self.subTest(role=role), tempfile.TemporaryDirectory() as directory:
                work, tools, pins = self.setup_work(directory)
                changed = files | {scalar.name + suffix: b"changed"}
                calls = []

                def command(args, **kwargs):
                    calls.append(args[0])
                    if args[0] == tools.compiler:
                        args[-1].mkdir()
                        for name, data in changed.items():
                            (args[-1] / name).write_bytes(data)
                    return SimpleNamespace(stdout=b"")

                with (
                    self.mock_pins(pins, SCALAR=scalar),
                    patch.object(HELPER["subprocess"], "run", side_effect=command),
                    self.assertRaisesRegex(ValueError, f"changed compiled {scalar.name} {role}"),
                ):
                    HELPER["stage_scalar"](ROOT, work, tools)
                self.assertNotIn(tools.bundler, calls)

    def test_a_changed_manifest_is_refused_with_both_digests_and_its_parts(self):
        manifest = json.dumps({"entries": [{"role": "plan", "sha256": "ab" * 32}]}).encode()
        files, scalar = self.emitted()
        with tempfile.TemporaryDirectory() as directory:
            work, tools, pins = self.setup_work(directory)
            calls = []

            def command(args, **kwargs):
                calls.append(args[0])
                if args[0] == tools.compiler:
                    args[-1].mkdir()
                    for name, data in files.items():
                        (args[-1] / name).write_bytes(data)
                elif args[:2] == (tools.bundler, "assemble"):
                    args[-1].mkdir()
                    (args[-1] / "manifest.json").write_bytes(manifest)
                return SimpleNamespace(stdout=b"")

            with (
                self.mock_pins(pins, SCALAR=scalar),
                patch.object(HELPER["subprocess"], "run", side_effect=command),
                self.assertRaisesRegex(ValueError, (
                    f"changed bundle manifest: pinned {HELPER['SCALAR'].manifest_sha}, "
                    f"found {sha256(manifest).hexdigest()}.*: plan {'ab' * 32}")),
            ):
                HELPER["stage_scalar"](ROOT, work, tools)
            self.assertEqual(calls, [tools.compiler, tools.zkir, tools.bundler])

    def test_a_measured_manifest_is_verified_and_returned_and_the_circuit_keeps_its_pin(self):
        manifest = json.dumps({"entries": []}).encode()
        measured = sha256(manifest).hexdigest()
        files, scalar = self.emitted()
        for changed in (False, True):
            with self.subTest(changed=changed), tempfile.TemporaryDirectory() as directory:
                work, tools, pins = self.setup_work(directory)
                verified = []

                def command(args, **kwargs):
                    if args[0] == tools.compiler:
                        args[-1].mkdir()
                        for name, data in files.items():
                            (args[-1] / name).write_bytes(b"changed" if changed else data)
                    elif args[0] == tools.zkir:
                        for key in args[-2:]:
                            key.write_bytes(key.name.encode())
                    elif args[:2] == (tools.bundler, "assemble"):
                        (args[-1] / "keys").mkdir(parents=True)
                        (args[-1] / "manifest.json").write_bytes(manifest)
                        for name in ("entrypoint.prover", "entrypoint.verifier"):
                            (args[-1] / "keys" / name).write_bytes(name.encode())
                    elif args[:2] == (tools.bundler, "verify"):
                        verified.append(args[-1])
                    return SimpleNamespace(stdout=b"")

                with self.mock_pins(pins), patch.object(HELPER["subprocess"], "run", side_effect=command):
                    operation = scalar._replace(manifest_sha=None)
                    if changed:
                        with self.assertRaisesRegex(ValueError, "changed compiled .* circuit: pinned"):
                            HELPER["stage_scalar"](ROOT, work, tools, operation)
                        continue
                    _, identities = HELPER["stage_scalar"](ROOT, work, tools, operation)
                self.assertEqual((identities["bundleManifestSha256"], verified), (measured, [measured]))

    def test_a_changed_descriptor_is_refused_with_both_digests(self):
        with tempfile.TemporaryDirectory() as directory:
            work, tools, pins = self.setup_work(directory)
            with (
                self.mock_pins(pins, assemble=lambda *_: None, GENESIS="0" * 64),
                self.assertRaisesRegex(ValueError, f"changed browser descriptor: pinned "
                                       f"{HELPER['DESCRIPTOR_SHA']}, found [0-9a-f]{{64}}. The desc"),
            ):
                HELPER["stage_scalar"](ROOT, work, tools)


if __name__ == "__main__":
    unittest.main()
