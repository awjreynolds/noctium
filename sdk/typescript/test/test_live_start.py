"""Check that no live run starts without the signed source part, on a synthetic work directory."""
import json
import os
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

import replay_qualification as qualification
import scalar_review
import synthetic_run as synthetic

OPERATION = scalar_review.OPERATION


class Start(unittest.TestCase):
    def setUp(self):
        folder = self.enterContext(TemporaryDirectory())
        self.work = Path(folder)
        self.reviewed = []
        coverage = {"registrySha256": synthetic.OPERATION["registrySha256"],
                    "reports": {OPERATION: {"evidence": {"operation": OPERATION}}}}
        for context in (
            patch.dict(os.environ, NOCTIUM_SDK_POLICY="sdk-development-v1"),
            patch.dict(qualification.COVERAGE, review=self.review(coverage), SDK={"report": lambda *paths: b"registry"}),
            patch.dict(qualification.VERIFY, checked=self.checked),
            patch.dict(qualification.CHECKER, check_operation=lambda report, operation: None),
            patch.object(qualification, "operation_profile", json.loads),
        ):
            self.enterContext(context)

    def review(self, coverage):
        def run(directory, *, live):
            self.assertEqual((directory, live), (self.work / "scalar-profile", True))
            return coverage
        return run

    def checked(self, path, pin):
        return {"sdk-registry.json": b"registry", "operation.json": synthetic.operation_raw()}.get(path.name, b"")

    def test_an_unsigned_source_part_stops_the_start(self):
        with (
            synthetic.signed_parts(synthetic.UNSIGNED),
            self.assertRaisesRegex(
                scalar_review.NotSigned, "the source part of the ScalarWitness review is not signed"
            ),
        ):
            qualification.verify_qualification(self.work)

    def test_a_signed_program_starts(self):
        with patch.object(scalar_review, "verify_source_review", side_effect=lambda *subject: self.reviewed.append(subject)):
            self.assertEqual(qualification.verify_qualification(self.work), synthetic.operation_raw())
        [(report, _, _, registry)] = self.reviewed
        self.assertEqual((report, registry), ({"operation": OPERATION}, b"registry"))


if __name__ == "__main__":
    unittest.main()
