#!/usr/bin/env python3
"""Exercise deployment corpus validation on mutations of a real replay."""
import argparse
from contextlib import contextmanager
from dataclasses import dataclass
import hashlib
import json
from pathlib import Path
import runpy
import shutil
import struct
import subprocess
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
SCRIPT = ROOT / "scripts/proofs/check-sdk-deployment-corpus.py"
HEADER = struct.Struct("<HI")
COUNT = 1 << 16
SAMPLE_SEEDS = (0, 19, 65535)


@dataclass(frozen=True)
class Row:
    offset: int
    length: int

    @property
    def payload_offset(self):
        return self.offset + HEADER.size


class DeploymentCorpus(unittest.TestCase):
    inputs = ()

    @classmethod
    def setUpClass(cls):
        cls.check = staticmethod(runpy.run_path(str(SCRIPT))["check_corpus"])
        corpus, cls.frames, cls.actions = cls.inputs
        cls.samples = {seed: (cls.actions / f"{seed}.deploy.bin").read_bytes() for seed in SAMPLE_SEEDS}
        scratch = tempfile.TemporaryDirectory(dir=corpus.parent)
        cls.addClassCleanup(scratch.cleanup)
        cls.corpus = Path(scratch.name) / "corpus.bin"
        cls.pin = Path(scratch.name) / "retained.json"
        shutil.copyfile(corpus, cls.corpus)

        baseline = cls.command("--output", cls.pin)
        if baseline.returncode:
            raise AssertionError(baseline.stderr)
        cls.baseline = json.loads(cls.pin.read_bytes())
        with cls.corpus.open("rb") as stream:
            cls.corpus_digest = hashlib.file_digest(stream, "sha256").hexdigest()
        cls.rows = []
        addresses = hashlib.sha256()
        with cls.corpus.open("rb") as stream:
            for _ in range(COUNT):
                offset = stream.tell()
                _, length = HEADER.unpack(stream.read(HEADER.size))
                cls.rows.append(Row(offset, length))
                addresses.update(hashlib.sha256(stream.read(length)).digest())
            cls.end = stream.tell()
        cls.address_digest = addresses.hexdigest()

    @classmethod
    def command(cls, *args):
        return subprocess.run(
            [sys.executable, "-B", SCRIPT, cls.corpus, cls.frames, cls.actions, *args],
            capture_output=True,
            text=True,
        )

    def read(self, offset, length):
        with self.corpus.open("rb") as stream:
            stream.seek(offset)
            return stream.read(length)

    @contextmanager
    def replace(self, offset, length, replacement):
        # Reuse one copy. Size changes are safe only at the end of the file.
        with self.corpus.open("r+b", buffering=0) as stream:
            stream.seek(offset)
            original = stream.read(length)
            self.assertEqual(len(original), length)
            if len(replacement) != length:
                self.assertEqual(offset + length, self.end)
            stream.seek(offset)
            stream.write(replacement)
            if len(replacement) != length:
                stream.truncate()
            try:
                yield
            finally:
                stream.seek(offset)
                stream.write(original)
                stream.truncate(self.end)

    def reject(self, message):
        with self.assertRaisesRegex(ValueError, message):
            self.check(self.corpus, self.samples)

    def test_valid_replay_and_retained_report(self):
        self.assertEqual(self.baseline["count"], COUNT)
        self.assertEqual(self.baseline["corpusSha256"], self.corpus_digest)
        self.assertEqual(self.baseline["addressCorpusSha256"], self.address_digest)
        self.assertIs(self.baseline["releaseCredit"], False)
        later = self.pin.with_name("later.json")
        later.write_text(json.dumps({**self.baseline, "commit": "1" * 40}))
        for retained in (self.pin, later):
            result = self.command("--verify", retained)
            self.assertEqual(result.returncode, 0, result.stderr)

    def test_swapped_rows(self):
        first, second, third = self.rows[:3]
        left = self.read(first.offset, second.offset - first.offset)
        right = self.read(second.offset, third.offset - second.offset)
        with self.replace(first.offset, len(left) + len(right), right + left):
            self.reject("Unexpected deployment seed")

    def test_missing_row(self):
        row = self.rows[-1]
        with self.replace(row.offset, HEADER.size + row.length, b""):
            self.reject("Truncated deployment record header")

    def test_length_out_of_bounds(self):
        with self.replace(0, HEADER.size, HEADER.pack(0, 0xFFFFFFFF)):
            self.reject("Deployment length out of bounds")

    def test_truncated_payload(self):
        with self.replace(self.end - 1, 1, b""):
            self.reject("Truncated tagged deployment")

    def test_crossed_samples(self):
        left, right = SAMPLE_SEEDS[:2]
        left_row, right_row = self.rows[left], self.rows[right]
        middle_start = self.rows[left + 1].offset
        middle = self.read(middle_start, right_row.offset - middle_start)
        crossed = (
            HEADER.pack(left, right_row.length) + self.samples[right]
            + middle
            + HEADER.pack(right, left_row.length) + self.samples[left]
        )
        length = self.rows[right + 1].offset - left_row.offset
        with self.replace(left_row.offset, length, crossed):
            self.reject("Sample deployment bytes differ")

    def test_repeated_address(self):
        previous = {}
        for seed, row in enumerate(self.rows):
            if seed in self.samples:
                continue
            earlier = previous.get(row.length)
            if earlier is not None:
                payload = self.read(earlier.payload_offset, earlier.length)
                with self.replace(row.payload_offset, row.length, payload):
                    self.reject("Duplicate deployment address")
                return
            previous[row.length] = row
        self.fail("Replay has no equal-length nonsampled rows")

    def test_corrupted_nonsampled_payload_fails_oracle(self):
        row = self.rows[1]
        offset = row.payload_offset + row.length - 1
        original = self.read(offset, 1)
        with self.replace(offset, 1, bytes([original[0] ^ 1])):
            self.reject("Independent deployment bytes differ for seed 1")

    def test_fault_in_both_sample_and_row_fails_oracle(self):
        row = self.rows[0]
        faults = {"old tag": (b"contract-deploy[v7]", b"contract-deploy[v6]"),
                  "field alignment": (b"\x40\x02", b"\x40\x41")}
        for name, (right, wrong) in faults.items():
            changed = self.samples[0].replace(right, wrong, 1)
            self.assertNotEqual(changed, self.samples[0])
            with self.subTest(name), self.replace(row.payload_offset, row.length, changed):
                with self.assertRaisesRegex(ValueError, "Independent deployment bytes differ for seed 0"):
                    self.check(self.corpus, {**self.samples, 0: changed})

    def test_interior_seed_encoding(self):
        # 256 is the first two-byte integer. Swap the action with 257 while
        # preserving the valid row header, length and ordering.
        row, other = self.rows[256:258]
        self.assertEqual(row.length, other.length)
        with self.replace(row.payload_offset, row.length, self.read(other.payload_offset, other.length)):
            self.reject("Independent deployment bytes differ for seed 256")

    def test_changed_retained_digest(self):
        wrong = self.pin.with_name("changed.json")
        wrong.write_text(json.dumps({**self.baseline, "corpusSha256": "0" * 64}, indent=2, sort_keys=True) + "\n")
        fresh = self.pin.with_name("fresh.json")
        verification = self.command("--verify", wrong, "--output", fresh)
        self.assertEqual(json.loads(fresh.read_bytes()), self.baseline)
        self.assertEqual(verification.returncode, 2, verification.stderr)
        self.assertIn("another corpusSha256 than the current record", verification.stderr)

    def test_trailing_byte(self):
        with self.replace(self.end, 0, b"\0"):
            self.reject("Unexpected data after the final SDK deployment record")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    for name in ("corpus", "frames", "actions"):
        parser.add_argument(name, type=Path)
    args = parser.parse_args()
    DeploymentCorpus.inputs = (args.corpus, args.frames, args.actions)
    unittest.main(argv=[__file__, "-v"])
