"""Exercise the shareable projection against a freshly checked operation."""
import json
from pathlib import Path
import sys
import unittest

from replay_evidence import PROFILE, STATE, evidence


class Projection(unittest.TestCase):
    def setUp(self):
        op = json.loads(raw)
        self.node = {
            "fixture": {"manifestSha256": op["manifestSha256"]}, "profile": PROFILE,
            "finalizedStateSha256": STATE, "lostSubmissionAcknowledgementRecovered": False,
            "privateCommitted": True, "recoveredInFreshProcess": True,
            "privateRevisionAfterCommit": "r2", "callReceipt": {"finalizedHeight": "7"},
            "retryCommit": {"privateRevision": "r2", "privateCommitted": True, "phase": "Committed"},
        }
        self.browser = {
            "manifestSha256": op["manifestSha256"], "planSha256": op["planSha256"],
            "passed": True, "workerRestarted": True, "dropAck": False, "staleRejected": False,
            "recovered": True, "privateCommits": 1, "digest": STATE, "finalizedHeight": "8",
        }

    def project(self, profile=None):
        return evidence(raw if profile is None else profile, self.node, self.browser, False)

    def test_hidden_fields(self):
        expected = self.project()
        self.node["callReceipt"]["private"] = "private-marker"
        self.node["fixture"]["wallet"] = "private-marker"
        self.browser["journal"] = {"key": "private-marker"}
        self.assertEqual(self.project(), expected)
        self.assertNotIn("private-marker", json.dumps(self.project()))

    def test_modified_profile(self):
        for field in ("scope", "operation", "excludedOperations", "private", "registrySha256",
                      "declaration", "entrypointIndex", "sourceSha256", "targetSha256"):
            with self.subTest(field=field), self.assertRaisesRegex(ValueError, "unexpected development"):
                self.project(json.dumps({**json.loads(raw), field: "private-marker"},
                                        separators=(",", ":")).encode())

    def test_heights(self):
        for host in (self.node["callReceipt"], self.browser):
            original = host["finalizedHeight"]
            for bad in ("private-marker", 7, "0", "01", "1\n", "２", str(2**64), {"key": "value"}):
                host["finalizedHeight"] = bad
                with self.subTest(value=bad), self.assertRaisesRegex(ValueError, "^invalid finalized height$"):
                    self.project()
            host["finalizedHeight"] = original

    def test_incomplete_or_crossed(self):
        for obj, field, bad in (
            (self.node, "privateCommitted", "false"),
            (self.node, "lostSubmissionAcknowledgementRecovered", 0),
            (self.node["retryCommit"], "privateCommitted", False),
            (self.node["retryCommit"], "privateRevision", "r3"),
            (self.node["fixture"], "manifestSha256", "wrong"),
            (self.browser, "planSha256", "wrong"),
            (self.browser, "workerRestarted", 1),
            (self.browser, "privateCommits", True),
            (self.browser, "privateCommits", 2),
            (self.browser, "digest", "wrong"),
        ):
            original = obj[field]
            obj[field] = bad
            with self.subTest(field=field), self.assertRaises(ValueError):
                self.project()
            obj[field] = original
        del self.node["retryCommit"]
        with self.assertRaisesRegex(ValueError, "^malformed host recovery report$"):
            self.project()


if __name__ == "__main__":
    raw = Path(sys.argv.pop(1)).read_bytes()
    unittest.main()
