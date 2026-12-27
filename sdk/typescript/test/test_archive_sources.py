"""Check that a host replay refuses an SDK archive packed from other sources. No host runs here."""
import hashlib
from pathlib import Path
import runpy
import shutil
import subprocess
import tempfile
import types
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[3]
REPLAY = runpy.run_path(str(ROOT / "scripts/proofs/replay-sdk-host-conformance.py"))
NATIVE_CLIENT = "web/noctium_witness_bg.wasm"


class ArchiveSources(unittest.TestCase):
    def test_an_archive_from_other_sources_is_never_reported_as_this_checkout(self):
        temporary = tempfile.TemporaryDirectory()
        self.addCleanup(temporary.cleanup)
        checkout, work = Path(temporary.name) / "checkout", Path(temporary.name) / "work"
        for host in ("node", "web"):
            (checkout / "sdk" / host).mkdir(parents=True)
            for path in (ROOT / "sdk" / host).glob("*.m*s"):
                shutil.copyfile(path, checkout / "sdk" / host / path.name)
        sdk = checkout / "sdk/typescript"
        shutil.copytree(ROOT / "sdk/typescript/src", sdk / "src")
        for name in ("package.json", "tsconfig.json"):
            shutil.copyfile(ROOT / "sdk/typescript" / name, sdk / name)
        (sdk / "node_modules").symlink_to(ROOT / "sdk/typescript/node_modules")
        subprocess.run([sdk / "node_modules/.bin/tsc", "-p", sdk / "tsconfig.json"], check=True)
        # The archive was packed from the checkout before any edit below.
        pins = {f"{host}/{path.name}": hashlib.sha256(path.read_bytes()).hexdigest()
                for host in ("node", "web") for path in (checkout / "sdk" / host).iterdir()}
        pins.update({f"typescript/dist/{path.name}": hashlib.sha256(path.read_bytes()).hexdigest()
                     for path in (sdk / "dist").iterdir()})

        web_package = REPLAY["web_package"]
        real = REPLAY["load"]
        native = []

        def load(path):
            module = real(path)
            if path.name == "replay-typescript-rust-k7.py":
                return dict(module, setup=lambda _work, _args: pins)
            module["verify_sources"].__globals__["ROOT"] = checkout
            # The native client needs a Rust build. test_sdk_host_conformance covers its comparison.
            return dict(module, verify_native=lambda _work, packed, member:
                        native.append((packed, member)))

        def unpack():
            shutil.rmtree(work, ignore_errors=True)
            work.mkdir()
            for name in ("bundle", "srs", "archive", "debug/runtime"):
                (work / name).parent.mkdir(exist_ok=True)
                (work / name).touch()
            context = types.SimpleNamespace(target=work, work=work, bundle=work / "bundle",
                                            srs=work / "srs", archive=work / "archive", library="runtime")
            with patch.dict(web_package.__globals__, load=load, run=lambda *_args, **_options: b""):
                return web_package(context, NATIVE_CLIENT)

        self.assertEqual(unpack()[2], pins)
        self.assertEqual(native, [(pins, NATIVE_CLIENT)])
        for name, message in (("web/transaction.mjs", "web/transaction.mjs differs from the current source"),
                              ("node/proof-worker.mjs", "node/proof-worker.mjs differs from the current source"),
                              ("typescript/src/transaction.ts", "transaction differs from the current source build")):
            path = checkout / "sdk" / name
            before = path.read_bytes()
            with self.subTest(edited=name):
                path.write_bytes(before + b"\nexport const edited = true\n")
                with self.assertRaisesRegex(SystemExit, message):
                    unpack()
            path.write_bytes(before)
        self.assertEqual(unpack()[2], pins)


if __name__ == "__main__":
    unittest.main()
