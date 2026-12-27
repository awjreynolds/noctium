import runpy
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
REVIEW = runpy.run_path(str(ROOT / "scripts/proofs/review-foundation-records.py"))


class FoundationRecordRefusals(unittest.TestCase):
    def test_record_digest_by_role(self):
        scratch = ROOT / "build/experiments"
        scratch.mkdir(parents=True, exist_ok=True)
        with tempfile.TemporaryDirectory(dir=scratch) as temporary:
            candidate = Path(temporary) / "candidate.json"
            for key, role in (("supplement", "supplement"), ("source_bridge", "source bridge"),
                              ("execution", "source execution")):
                read = REVIEW["read_" + key]
                record = key.upper() + "_RECORD"
                with self.subTest(role=role), patch.dict(read.__globals__, {record: candidate}):
                    candidate.write_bytes(REVIEW[record].read_bytes())
                    self.assertTrue(read())
                    candidate.write_bytes(candidate.read_bytes() + b" ")
                    with self.assertRaises(ValueError) as caught:
                        read()
                    self.assertEqual(str(caught.exception),
                                     f"Foundation {role} differs from reviewed evidence, repeat the source audit and review")


if __name__ == "__main__":
    unittest.main()
