#!/usr/bin/env python3
"""Exercise the exhaustive constructor ABI frame check."""
import json
from pathlib import Path
import runpy
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
CHECK = runpy.run_path(str(ROOT / "scripts/proofs/check-sdk-initializer-abi.py"))


class ConstructorFrames(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.frames = [(json.dumps({"seedValue": str(seed)}, separators=(",", ":")) + "\n").encode()
                      for seed in range(65536)]

    def setUp(self):
        directory = tempfile.TemporaryDirectory()
        self.addCleanup(directory.cleanup)
        self.path = Path(directory.name) / "lean.jsonl"

    def check(self, frames):
        self.path.write_bytes(b"".join(frames))
        CHECK["check_frames"](self.path)

    def test_complete_canonical_corpus(self):
        self.check(self.frames)

    def test_missing_last_seed(self):
        with self.assertRaisesRegex(ValueError, "seed 65535"):
            self.check(self.frames[:-1])

    def test_replaced_seed(self):
        crossed = list(self.frames)
        crossed[321] = self.frames[322]
        with self.assertRaisesRegex(ValueError, "seed 321"):
            self.check(crossed)

    def test_decimal_number_instead_of_string(self):
        with self.assertRaisesRegex(ValueError, "seed 0"):
            self.check([b'{"seedValue":0}\n', *self.frames[1:]])

    def test_extra_record_after_last_seed(self):
        with self.assertRaisesRegex(ValueError, "after the final"):
            self.check([*self.frames, self.frames[0]])


if __name__ == "__main__":
    unittest.main()
