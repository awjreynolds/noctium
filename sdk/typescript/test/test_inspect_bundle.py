"""Check the installed inspection bundle without opening a browser or ledger."""
from copy import deepcopy
import json
from pathlib import Path
import unittest
from unittest.mock import patch

import replay_browser_inspect as runner
import replay_versions as versions


class InspectionBundle(unittest.TestCase):
    def test_non_browser_probes(self):
        def probe(tool, command, pattern):
            self.assertNotEqual(tool, "chrome")
            if tool == "node":
                return ("24.14.1", "darwin", "arm64")
            return ("1.0.0",)

        with patch.object(versions, "_probe", side_effect=probe):
            self.assertNotIn("chrome", versions.capture_non_browser_versions())

    def test_node_mode(self):
        with patch.object(runner.build, "capture_versions", side_effect=AssertionError("browser probe")), \
                patch.object(runner.build, "verify_qualification", return_value=b"op"), \
                patch.object(runner.build, "build_identity", return_value={}), \
                patch.object(runner, "capture_non_browser_versions", return_value={}), \
                patch.dict(runner.os.environ, CARGO_TARGET_DIR="target"), \
                patch.object(Path, "read_bytes", return_value=b"{}"), \
                patch.dict(runner.build.SDK, head_report=lambda name: b'{"toolVersions":{"chrome":"1"}}',
                           HEAD_REPORTS={runner.NAMED_CRASH_NAME: runner.build.sha(b'{"toolVersions":{"chrome":"1"}}')}):
            with self.assertRaisesRegex(ValueError, "Node SDK build"):
                runner.inputs(Path("prepared"), False)

    def test_host_identity(self):
        record = json.loads(runner.RECORD.read_bytes())
        self.assertEqual(len(runner.review(runner.RECORD.read_bytes(), runner.PIN)), 6)
        self.assertEqual(record["client"]["host"], "node-bundle")
        self.assertNotIn(runner.BRIDGE, record["client"]["driverSha256"])
        with self.assertRaises(ValueError):
            runner.validate(record, chrome=True)
        for key in record["client"]:
            changed = deepcopy(record)
            changed["client"][key] = "other"
            with self.subTest(key=key), self.assertRaises(ValueError):
                runner.validate(changed)

    def test_transcript_and_scope(self):
        record = json.loads(runner.RECORD.read_bytes())
        for key, value in (("transcriptSha256", "0" * 64), ("attemptId", "private"), ("seedValue", "1")):
            changed = deepcopy(record)
            changed["finality"]["deployments"][0][key] = value
            with self.subTest(key=key), self.assertRaises(ValueError):
                runner.validate(changed)
        record["finality"]["releaseCredit"] = True
        with self.assertRaises(ValueError):
            runner.validate(record)

    def test_reject_old_receipts(self):
        record = json.loads(runner.RECORD.read_bytes())
        previous = json.loads((runner.DOCS / "sdk-generated-inspection-finality.json").read_bytes())
        del previous["generatedClientSha256"]
        record["finality"] = previous
        with self.assertRaises(ValueError):
            runner.validate(record)
