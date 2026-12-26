"""Offline controls for the retained K9 conformance projection."""
import json
from pathlib import Path
import runpy
import unittest

ROOT = Path(__file__).resolve().parents[1]
RELEASES = json.loads((ROOT / "midnight-releases.json").read_text())["releases"]
COMMIT, = (row["commit"] for row in RELEASES if row["name"] == "zkir")
MOD = runpy.run_path(str(ROOT / "scripts/proofs/private-claim-host-conformance.py"))


class PrivateClaimHostConformanceTests(unittest.TestCase):
    def setUp(self):
        self.raw = (ROOT / MOD["REPORT_PATH"]).read_bytes()
        self.files = {path: (ROOT / path).read_bytes() for path in MOD["PUBLICATION_PINS"]}

    def test_retained_scope_has_open_requirements(self):
        result = MOD["project"](self.raw, self.files)
        self.assertEqual(result["subject"], {
            "operation": "PrivateClaim.claim", "profile": "midnight-ledger-10-zkir-4.0.0-rc.2", "k": 9,
        })
        self.assertEqual(set(result["hostPlatforms"]), {"android", "cpp", "rust", "swift"})
        self.assertTrue(result["publicationInputMatches"][MOD["TARGET_PATH"]])
        self.assertFalse(result["hostBinaryProvenanceChecked"])
        self.assertFalse(result["releaseApproved"])
        self.assertIn("witnessToReceipt", result["openRequirements"])

    def test_drift_does_not_grant_binary_provenance(self):
        key = "runtime/Cargo.toml"
        changed = self.files | {key: self.files[key] + b"\n# Unrelated dependency file edit\n"}
        result = MOD["project"](self.raw, changed)
        self.assertFalse(result["publicationInputMatches"][key])
        self.assertFalse(result["hostBinaryProvenanceChecked"])

    def test_crossed_release_and_lock_rejected(self):
        changed = json.loads(self.raw)
        changed["releaseApproved"] = True
        with self.assertRaisesRegex(ValueError, "changed four-host"):
            MOD["project"](json.dumps(changed).encode(), self.files)
        lock = "runtime/Cargo.lock"
        lock_bytes = self.files[lock]
        changed_lock = lock_bytes.replace(COMMIT.encode(), b"0" * 40)
        self.assertNotEqual(changed_lock, lock_bytes)
        with self.assertRaisesRegex(ValueError, "wrong zkir lock"):
            MOD["project"](self.raw, self.files | {lock: changed_lock})
        with self.assertRaisesRegex(ValueError, "changed K9 target"):
            key = MOD["TARGET_PATH"]
            MOD["project"](self.raw, self.files | {key: self.files[key] + b" "})


if __name__ == "__main__":
    unittest.main()
