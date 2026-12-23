#!/usr/bin/env python3
"""Controls for the saved ConfidentialToken circuit check. Needs no compiler."""

import json
import runpy
import unittest
from pathlib import Path
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
CHECK = runpy.run_path(str(ROOT / "scripts/check-confidential-token-fixtures.py"))
TARGET = json.loads((ROOT / CHECK["PROFILE"]).read_bytes())["name"]
SAVED = ("Token.mint.zkir", "Token.mint.impact.json", "Token.mint.witness.control.json")


class FixtureControls(unittest.TestCase):
    def setUp(self):
        scratch = TemporaryDirectory()
        self.addCleanup(scratch.cleanup)
        self.saved, self.emitted = (Path(scratch.name) / name for name in ("saved", "emitted"))
        self.saved.mkdir()
        self.emitted.mkdir()
        for name in SAVED:
            for directory in (self.saved, self.emitted):
                (directory / name).write_text(name)
        (self.emitted / "Token.mint.witness.json").write_text("binding")
        self.manifest(TARGET)

    def manifest(self, target):
        (self.emitted / "noctium.json").write_text(json.dumps({"target": target}))

    def differences(self):
        return CHECK["differences"](self.saved, self.emitted)

    def test_accepts_matching_files(self):
        self.assertEqual(self.differences(), [])

    def test_rejects_one_altered_byte_in_each_kind_of_file(self):
        for name in SAVED:
            original = (self.saved / name).read_bytes()
            (self.saved / name).write_bytes(original[:-1] + b"?")
            self.assertEqual(self.differences(), [f"changed: {name}"])
            (self.saved / name).write_bytes(original)

    def test_rejects_a_missing_file(self):
        (self.saved / SAVED[1]).unlink()
        self.assertEqual(self.differences(), [f"missing: {SAVED[1]}"])

    def test_rejects_an_extra_entrypoint_on_either_side(self):
        (self.emitted / "Token.added.zkir").write_text("new")
        (self.saved / "Token.removed.zkir").write_text("old")
        self.assertEqual(
            self.differences(),
            ["missing: Token.added.zkir", "no longer emitted: Token.removed.zkir"],
        )

    def test_rejects_the_wrong_profile_even_when_bytes_match(self):
        self.manifest("midnight-ledger-9")
        self.assertIn("wrong profile", self.differences()[0])

    def test_rejects_an_empty_emission(self):
        for directory in (self.saved, self.emitted):
            for path in directory.glob("Token.*"):
                path.unlink()
        self.assertEqual(self.differences(), ["the compiler emitted no relations"])

    def test_write_replaces_changed_and_removed_files(self):
        (self.saved / SAVED[0]).write_text("stale")
        (self.saved / "Token.removed.zkir").write_text("old")
        CHECK["write"](self.saved, self.emitted)
        self.assertEqual(self.differences(), [])


if __name__ == "__main__":
    unittest.main()
