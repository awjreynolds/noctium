import hashlib
import json
from pathlib import Path
import shutil
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
import claim_fixtures
import record_pins


class ProofPins(unittest.TestCase):
    def setUp(self):
        scratch = tempfile.TemporaryDirectory()
        self.addCleanup(scratch.cleanup)
        self.root = Path(scratch.name)
        self.directory = self.root / "tests/fixtures/claim-manifests"
        for name in ("tests/fixtures/claim-manifests/deployment.json", "scripts/record-pins/private-claim.json",
                     "runtime/include/noctium_native.h"):
            (self.root / name).parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(ROOT / name, self.root / name)

    def test_fixture_preserves_deployment_except_for_the_header(self):
        claim_fixtures.write(self.root)
        old, new = [json.loads((self.directory / name).read_bytes()) for name in ("deployment.json", "fixture.json")]
        for doc, path in ((old, self.directory / "abi.schema.json"), (new, self.root / "runtime/include/noctium_native.h")):
            row, = [item for item in doc["entries"] if item["role"] == "abi"]
            self.assertEqual(row["sha256"], hashlib.sha256(path.read_bytes()).hexdigest())
            self.assertEqual(row["size"], path.stat().st_size)
            self.assertEqual(row["path"], "schema/" + path.name)
            doc["entries"].remove(row)
        self.assertEqual(old, new)
        self.assertEqual(record_pins.digests("claim-fixtures", self.root),
                         record_pins.load("claim-fixtures", record_pins.OWNERS["claim-fixtures"], self.root))

    def test_changed_deployment_with_old_pin(self):
        path = self.directory / "deployment.json"
        path.write_bytes(path.read_bytes() + b" ")
        with self.assertRaisesRegex(ValueError, "unverified deployment"):
            claim_fixtures.write(self.root)
