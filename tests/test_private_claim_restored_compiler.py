"""The restored PrivateClaim record names the compiler of the audit that it continues."""
import copy
from pathlib import Path
import runpy
import unittest
from unittest.mock import patch

RESTORED = runpy.run_path(str(Path(__file__).with_name("check-private-claim-restored.py")))
RECONSTRUCT = RESTORED["reconstruct"]
encode, digest = RESTORED["encode"], RESTORED["digest"]


class RestoredCompilerTests(unittest.TestCase):
    def setUp(self):
        audits = [{"compilerDigest": "c" * 64, "observations": [{}, {"contractStateSha256": "e" * 64}],
                   "currentFinalizedHeight": height, "currentFinalizedHash": str(height) * 64}
                  for height in (1, 2, 3)]
        header = {**RESTORED["HEADER"], **{field: digest(encode(audit)) for field, audit in zip(
            ("previousAuditSha256", "auditSha256", "reconstructedAuditSha256"), audits, strict=True)}}
        pinned = patch.dict(RECONSTRUCT.__globals__, HEADER=header)
        pinned.start()
        self.addCleanup(pinned.stop)
        self.audits = audits
        self.record = {
            **header, "compilerDigest": "c" * 64,
            "currentFinalizedHeight": 2, "currentFinalizedHash": "2" * 64,
            "reconstructedFinalizedHeight": 3, "reconstructedFinalizedHash": "3" * 64}
        self.assertEqual(RECONSTRUCT(self.record, audits[0]), audits)

    def test_a_missing_or_different_compiler_digest_is_refused(self):
        without = {key: value for key, value in self.record.items() if key != "compilerDigest"}
        other = {**self.record, "compilerDigest": "d" * 64}
        for record, reason in ((without, "the record names no compiler digest"),
                               (other, "the record names another compiler digest than its bundles")):
            with self.subTest(reason=reason), self.assertRaisesRegex(ValueError, f"^{reason}$"):
                RECONSTRUCT(record, self.audits[0])

    def test_an_audit_without_a_compiler_digest_is_refused(self):
        original = copy.deepcopy(self.audits[0])
        del original["compilerDigest"]
        with self.assertRaisesRegex(ValueError, "^the record names no compiler digest$"):
            RECONSTRUCT(self.record, original)

    def test_every_listed_mutation_is_refused(self):
        self.assertEqual(RESTORED["controls"](self.record, self.audits[0]), 19)


if __name__ == "__main__":
    unittest.main()
