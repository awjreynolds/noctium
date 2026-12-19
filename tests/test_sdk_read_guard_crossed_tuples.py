"""Test package, edition, and supplement joins with a synthetic read-guard report."""

from copy import deepcopy
from hashlib import sha256
import json
from pathlib import Path
import sys
import unittest


ROOT = next(parent for parent in Path(__file__).resolve().parents
            if (parent / "sdk/typescript/test/replay_corpus.py").is_file())
sys.path.insert(0, str(ROOT / "sdk/typescript/test"))
from replay_corpus import EDITION, audit_fields, progress_fields, read_guard_fields


DOCS = ROOT / "docs/development"
BOOTSTRAP_PIN = "71a4160bd62d17fe49f831c72a23d817099bc09a396caf9288d22a1a9215ec55"
READ_ARCHIVE_PIN = "e11222f8fed18765ac6ebad5377b46077773c46de22702670aa8b90ce46d46f6"
READ_INVENTORY_PIN = "03e5a7d8bcac8e76a3b5d72a401c8dfd9b88c220b9088ee542825ea7c2b3a0b7"
READ_SUPPLEMENT_PIN = "ba349fd77d0a2878e43f63b28d69ac387a9eb5b5a160e9695c8a1a7786096398"
SUPERSEDED_SUPPLEMENT_PIN = "40591428155791e95c5b1ca2d1d3f8d92712fafb6d243c24edf95dacbadeb95a"

# These are the two member differences measured between the pinned historical
# bootstrap inventory and the read-guard tarball. No build output is required.
READ_MEMBER_CHANGES = {
    "README.md": "96b249e705bf64f9eba3814554013cb6b8ffd50609adffea18d477322a2dbf3c",
    "typescript/dist/binding.js": "df5c24ac06d2c8e2e577d5da2339a390e9d874c834e29f750b728b50c8f643c6",
}


class ReadGuardCrossedTuples(unittest.TestCase):
    def setUp(self):
        raw = (DOCS / "sdk-scalar-bootstrap-2026-12-18.json").read_bytes()
        self.assertEqual(sha256(raw).hexdigest(), BOOTSTRAP_PIN)
        self.historical = json.loads(raw)
        self.read_guard = deepcopy(self.historical)
        # Reuse historical receipt framing for the schema check. Attaching new
        # pins here is synthetic and supplies no evidence about those receipts.
        build = self.read_guard["buildSha256"]
        build["archive"] = READ_ARCHIVE_PIN
        build["installedFiles"].update(READ_MEMBER_CHANGES)
        inventory = json.dumps(build["installedFiles"], sort_keys=True, separators=(",", ":")).encode()
        self.assertEqual(sha256(inventory).hexdigest(), READ_INVENTORY_PIN)
        build["scalarDevelopmentEdition"] = sha256((DOCS / "sdk-scalar-edition-read-guard.json").read_bytes()).hexdigest()
        self.read_guard["sdkSupplementSha256"] = READ_SUPPLEMENT_PIN

    def test_exact_tuples_pass_their_own_check(self):
        self.assertEqual(progress_fields(self.historical, bootstrap=True)["sdkSupplementSha256"],
                         self.historical["sdkSupplementSha256"])
        self.assertEqual(read_guard_fields(self.read_guard)["sdkSupplementSha256"], READ_SUPPLEMENT_PIN)
        with self.assertRaises(ValueError):
            read_guard_fields(self.historical)
        with self.assertRaises(ValueError):
            progress_fields(self.read_guard, bootstrap=True)

    def test_crossed_archive_edition_and_inventory(self):
        for accept, candidate, other in (
            (read_guard_fields, self.read_guard, self.historical),
            (lambda report: progress_fields(report, bootstrap=True), self.historical, self.read_guard),
        ):
            for fields in (
                ("archive",),
                ("scalarDevelopmentEdition",),
                ("installedFiles",),
                ("archive", "installedFiles"),
            ):
                with self.subTest(candidate=candidate["sdkSupplementSha256"], fields=fields):
                    crossed = deepcopy(candidate)
                    crossed["buildSha256"].update({field: other["buildSha256"][field] for field in fields})
                    with self.assertRaises(ValueError):
                        accept(crossed)

    def test_crossed_supplements_fail_with_the_correct_package_and_edition(self):
        for bad in (self.historical["sdkSupplementSha256"], SUPERSEDED_SUPPLEMENT_PIN):
            with self.subTest(supplement=bad), self.assertRaises(ValueError):
                read_guard_fields(dict(self.read_guard, sdkSupplementSha256=bad))
        with self.assertRaises(ValueError):
            progress_fields(dict(self.historical, sdkSupplementSha256=READ_SUPPLEMENT_PIN), bootstrap=True)

    def test_retained_read_guard_rejects_the_current_edition_pin(self):
        original = self.read_guard["buildSha256"]["scalarDevelopmentEdition"]
        self.assertEqual(original, EDITION["READ_GUARD_RECORD_PIN"])
        self.assertNotEqual(original, EDITION["RECORD_PIN"])
        current = deepcopy(self.read_guard)
        current["buildSha256"]["scalarDevelopmentEdition"] = EDITION["RECORD_PIN"]
        with self.assertRaises(ValueError):
            audit_fields(current, bootstrap=True, current_edition=True)
        current["buildSha256"]["installedFiles"]["typescript/dist/binding.js"] = "7d45c1f44936ccc17af35a5ce07c16f595b14f5e230fe139b6e65fd12b75240d"
        audit_fields(current, bootstrap=True, current_edition=True)
        with self.assertRaises(ValueError):
            read_guard_fields(current)
        with self.assertRaises(ValueError):
            audit_fields(current, bootstrap=True, read_guard_edition=True)

    def test_crossed_compiled_binding_fails_even_with_read_guard_archive(self):
        self.read_guard["buildSha256"]["installedFiles"]["typescript/dist/binding.js"] = (
            self.historical["buildSha256"]["installedFiles"]["typescript/dist/binding.js"]
        )
        with self.assertRaises(ValueError):
            audit_fields(self.read_guard, bootstrap=True, read_guard_edition=True)
        with self.assertRaises(ValueError):
            read_guard_fields(self.read_guard)


if __name__ == "__main__":
    unittest.main()
