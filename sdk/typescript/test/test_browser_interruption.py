"""Offline controls for the funded browser interruption report."""
from copy import deepcopy
import json
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

import replay_browser_interruption as browser


class BrowserInterruption(unittest.TestCase):
    def setUp(self):
        self.raw = browser.RECORD.read_bytes()
        self.result = browser.review(self.raw, browser.PIN)
        self.rows = self.result["receipts"]

    def reject(self, record):
        # Supply a new outer pin to exercise the checks beneath the digest.
        data = (json.dumps(record, sort_keys=True) + "\n").encode()
        with self.assertRaises((ValueError, browser.HOSTS["HISTORY"]["EvidenceError"])):
            browser.review(data, browser.sha(data))

    def test_scope_and_writer_evidence(self):
        with self.assertRaisesRegex(ValueError, "unreviewed worker"):
            browser.review(self.raw, "0" * 64)
        for key, value in [
            ("parentReportSha256", "0" * 64), ("boundary", "before-commit"),
            ("releaseApproved", True), ("privateJournal", {}), ("scope", "node"),
            *[(k, v) for k in browser.FLAGS for v in (1, False)],
        ]:
            with self.subTest(key=key, value=value):
                self.reject({**self.result, key: value})
        for key in browser.HARNESS:
            pins = {**self.result["harnessSha256"], key: "0" * 64}
            self.reject({**self.result, "harnessSha256": pins})

    def test_distinct_from_existing_receipts(self):
        old = json.loads(browser.SDK["head_report"](browser.PROCESSOR_CRASH_NAME))
        prior = old["publicReceipts"]["normal"]["node"]["deployment"]
        for key in ("transactionId", "extrinsicHash", "contractAddress"):
            changed = deepcopy(self.result)
            for role in (self.rows if key == "contractAddress" else ["secondCall"]):
                changed["receipts"][role][key] = prior[key]
            browser.FINALITY["validate_continuation"](changed["receipts"])
            with self.subTest(key=key):
                self.reject(changed)

    def test_finality_and_start(self):
        self.reject({**self.result, "start": {"height": self.rows["deployment"]["height"],
                                              "blockHash": "1" * 64}})
        crossed = {**self.rows, "call": self.rows["secondCall"], "secondCall": self.rows["call"]}
        self.reject({**self.result, "receipts": crossed})
        for role in self.rows:
            changed = deepcopy(self.result)
            changed["receipts"][role]["contractStateSha256"] = "0" * 64
            self.reject(changed)
            del changed["receipts"][role]
            self.reject(changed)

    def test_live_projection_requires_all_flags(self):
        host = dict.fromkeys(browser.FLAGS, True)
        host["followupReceipt"] = self.rows["secondCall"]
        pair = {key: self.rows[key] for key in ("deployment", "call")}
        with patch.object(browser, "check_live_host", return_value=pair) as live:
            self.assertEqual(browser.projection(b"op", host, {}), self.rows)
            live.assert_called_once_with(b"op", "browser", host, True, {}, browser.FINALITY["validate"])
            for key in browser.FLAGS:
                for bad in (1, False, None):
                    with self.subTest(key=key, bad=bad), self.assertRaisesRegex(ValueError, "missing interrupted"):
                        browser.projection(b"op", {**host, key: bad}, {})

    def test_stage_rejects_corruption_links_and_extra_files(self):
        with tempfile.TemporaryDirectory() as scratch:
            root = Path(scratch).resolve()
            web = root / "web"
            web.mkdir()
            target = web / "mode.json"
            expected = {target.name: browser.sha(b"original")}
            target.write_bytes(b"original")
            browser.verify_stage(web, expected)
            target.write_bytes(b"changed")
            with self.assertRaisesRegex(ValueError, "changed browser input"):
                browser.verify_stage(web, expected)
            target.write_bytes(b"original")
            extra = web / "extra"
            extra.touch()
            with self.assertRaisesRegex(ValueError, "unexpected served"):
                browser.verify_stage(web, expected)
            extra.unlink()
            target.rename(root / "original")
            target.symlink_to(root / "original")
            with self.assertRaisesRegex(ValueError, "linked input"):
                browser.verify_stage(web, expected)

    def test_driver_change_during_preparation(self):
        with tempfile.TemporaryDirectory() as scratch:
            root = Path(scratch).resolve()
            drivers = self.result["harnessSha256"]
            web = root / "web"
            web.mkdir()
            for source in browser.HARNESS.values():
                (root / source).write_bytes((browser.HERE / source).read_bytes())
            with patch.object(browser, "HERE", root):
                browser.stage_drivers(web, drivers)
                browser.verify_stage(web, drivers)
                for source in browser.HARNESS.values():
                    path = root / source
                    original = path.read_bytes()
                    path.write_bytes(original + b" ")
                    with self.assertRaisesRegex(ValueError, "changed browser input"):
                        browser.stage_drivers(web, drivers)
                    path.write_bytes(original)
