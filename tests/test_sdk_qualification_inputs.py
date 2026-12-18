"""Reject missing or changed public inputs before SDK qualification."""
from hashlib import sha256
import os
from pathlib import Path
import runpy
import tempfile
from types import SimpleNamespace
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
HELPER = runpy.run_path(str(ROOT / "sdk/typescript/test/prepare-qualification.py"))
PARAMETERS = (
    "bls_midnight_2p7",
    "bls_midnight_2p13",
    "dust/10/spend.bzkir",
    "dust/10/spend.prover",
    "dust/10/spend.verifier",
)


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

    def mock_pin_sources(self, pins):
        return patch.object(HELPER["runpy"], "run_path", side_effect=[
            {"SRS": {13: pins[PARAMETERS[1]]}, "DUST": {name: pins[name] for name in PARAMETERS[2:]}},
            {"SRS": pins[PARAMETERS[0]], "GENESIS": ""},
        ])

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
                    with self.mock_pin_sources(pins), patch.object(HELPER["subprocess"], "run") as command:
                        with self.assertRaisesRegex(FileNotFoundError if missing else ValueError, path.name):
                            HELPER["stage"](ROOT, work, tools)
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
                (args[-1] / (HELPER["OPERATION"] + ".zkir")).write_bytes(b"different circuit")
                return SimpleNamespace(stdout=b"")

            with (
                self.mock_pin_sources(pins),
                patch.object(HELPER["subprocess"], "run", side_effect=compile_wrong_circuit) as command,
                self.assertRaisesRegex(ValueError, "changed compiled ScalarWitness circuit"),
            ):
                HELPER["stage"](ROOT, work, tools)
            command.assert_called_once()

    def test_checks_manifest_bytes_even_if_the_bundler_reports_success(self):
        with tempfile.TemporaryDirectory() as directory:
            work, tools, pins = self.setup_work(directory)
            calls = []

            def command(args, **kwargs):
                calls.append(args[0])
                if args[0] == tools.compiler:
                    args[-1].mkdir()
                    (args[-1] / (HELPER["OPERATION"] + ".zkir")).write_bytes(b"circuit")
                elif args[:2] == (tools.bundler, "assemble"):
                    args[-1].mkdir()
                    (args[-1] / "manifest.json").write_bytes(b"changed")
                return SimpleNamespace(stdout=b"")

            stage = HELPER["stage"]
            with (
                self.mock_pin_sources(pins),
                patch.object(HELPER["subprocess"], "run", side_effect=command),
                patch.dict(stage.__globals__, CIRCUIT_SHA=sha256(b"circuit").hexdigest()),
                self.assertRaisesRegex(ValueError, "changed historical bundle manifest"),
            ):
                stage(ROOT, work, tools)
            self.assertEqual(calls, [tools.compiler, tools.zkir, "git", tools.bundler, tools.bundler])


if __name__ == "__main__":
    unittest.main()
