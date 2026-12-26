"""Each JavaScript folder installs one copy of a Midnight WebAssembly package.

Two copies are two WebAssembly modules. A wallet refuses the objects of the other module.
"""
import json
from pathlib import Path
import subprocess
import unittest

ROOT = Path(__file__).resolve().parents[1]
WASM = ("@midnightntwrk/ledger-v10", "@midnightntwrk/onchain-runtime-v5", "@midnightntwrk/zkir-v4")


def wrong_copies(lock, listed):
    """List the WebAssembly packages that are not one copy of the listed version."""
    found = {}
    for path, entry in lock["packages"].items():
        name = path.rpartition("node_modules/")[2]
        if name in WASM:
            found.setdefault(name, []).append(entry["version"])
    return {name: versions for name, versions in found.items() if versions != [listed[name]]}


class NpmLedgerCopies(unittest.TestCase):
    def setUp(self):
        releases = json.loads((ROOT / "midnight-releases.json").read_text())["releases"]
        self.listed = {name: pin["version"] if isinstance(pin, dict) else pin
                       for release in releases for name, pin in release.get("npm", {}).items()
                       if name in WASM}

    def test_each_lock_file_has_one_listed_copy(self):
        self.assertEqual(set(self.listed), set(WASM))
        locks = subprocess.run(["git", "ls-files", "*package-lock.json"], cwd=ROOT, check=True,
                               capture_output=True, text=True).stdout.split()
        self.assertTrue(locks)
        for name in locks:
            with self.subTest(name):
                self.assertEqual(wrong_copies(json.loads((ROOT / name).read_text()), self.listed), {})

    def test_a_second_or_older_copy_is_reported(self):
        name, version = WASM[0], self.listed[WASM[0]]
        entry = {"version": version}
        nested = f"node_modules/@midnightntwrk/wallet-sdk/node_modules/{name}"
        self.assertEqual(wrong_copies({"packages": {f"node_modules/{name}": entry}}, self.listed), {})
        self.assertEqual(
            wrong_copies({"packages": {f"node_modules/{name}": entry, nested: entry}}, self.listed),
            {name: [version, version]})
        self.assertEqual(
            wrong_copies({"packages": {nested: {"version": "1.0.0-rc.0"}}}, self.listed),
            {name: ["1.0.0-rc.0"]})


if __name__ == "__main__":
    unittest.main()
