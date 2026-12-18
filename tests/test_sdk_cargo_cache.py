"""Check the Linux SDK cache inventory with synthetic compiler outputs."""
from pathlib import Path
import os
import runpy
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
stage = runpy.run_path(str(ROOT / "sdk/typescript/test/stage-cargo-cache.py"))["stage"]


class CargoCache(unittest.TestCase):
    def test_profile_budget_and_ledger_exclusion(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            target = root / "build"
            native = "debug"
            wasm = ("wasm", "wasm32-unknown-unknown/wasm")
            for name in (native, *wasm, "zkir", "private-ledger"):
                path = target / name
                path.mkdir(parents=True)
                (path / "output").write_bytes(os.urandom(4096))
            full = root / "full"
            self.assertEqual(stage(target, full), [native, *wasm, "zkir"])
            self.assertFalse((full / "private-ledger").exists())
            self.assertTrue((full / "debug/output").samefile(target / "debug/output"))
            self.assertEqual(stage(target, root / "empty", 0), [])
            # After the native profile, only one MiB remains. Skip both WASM
            # halves together and still admit the smaller standalone tool.
            self.assertEqual(stage(target, root / "limited", 2), [native, "zkir"])
            (target / "debug/output").write_bytes(os.urandom(3 * 1024 * 1024))
            self.assertEqual(stage(target, root / "large", 2), list(wasm))
            (target / wasm[0]).rename(target / "unrelated")
            self.assertEqual(stage(target, root / "partial"), [native, "zkir"])


if __name__ == "__main__":
    unittest.main()
