"""Bind interruption reports to the reviewed process test, receipts and schedule."""
from copy import deepcopy
import json
import unittest
from unittest.mock import patch

import replay_browser_process as process
import replay_browser_interruption as worker


class ProcessReport(unittest.TestCase):
    def setUp(self):
        self.parent = worker.review(worker.RECORD.read_bytes(), worker.PIN)
        self.raw = process.RECORD.read_bytes()
        self.record = process.review(self.raw, process.PIN, self.parent)

    def reject(self, record):
        raw = (json.dumps(record, sort_keys=True) + "\n").encode()
        with self.assertRaises((ValueError, worker.HOSTS["HISTORY"]["EvidenceError"])):
            process.review(raw, worker.sha(raw), self.parent)

    def test_reviewed_inputs(self):
        with self.assertRaisesRegex(ValueError, "unreviewed browser"):
            process.review(self.raw, "0" * 64, self.parent)
        for key in process.DRIVERS:
            with self.subTest(key=key):
                self.reject({**self.record, "driverSha256": {**self.record["driverSha256"], key: "0" * 64}})

    def test_release_scope_and_provenance(self):
        for key, value in [
            ("workerReportSha256", "1" * 64), ("boundary", "Accepted"), ("releaseApproved", True),
            ("submissions", {"write": ["deployment"], "recover": ["call", "secondCall"]}),
            ("observedFirstCallBeforeFollowupSubmit", False), ("privatePayload", ""),
            *[(key, 1) for key in process.FLAGS],
        ]:
            with self.subTest(key=key):
                self.reject({**self.record, key: value})

    def test_distinct_from_worker_and_ledger_history(self):
        for record in [self.parent, self.record]:
            crossed = deepcopy(self.record)
            if record is self.parent:
                crossed["receipts"] = record["receipts"]
                crossed["start"] = record["start"]
            else:
                old = json.loads(worker.SDK["head_report"](worker.PROCESSOR_CRASH_NAME))
                prior = old["publicReceipts"]["normal"]["browser"]["call"]
                crossed["receipts"]["call"]["transactionId"] = prior["transactionId"]
            self.reject(crossed)

    def test_flags_required_before_live_audit(self):
        rows = self.record["receipts"]
        host = dict.fromkeys(process.FLAGS, True)
        host["followupReceipt"] = rows["secondCall"]
        pair = {key: rows[key] for key in ("deployment", "call")}
        with patch.object(process, "check_live_host", return_value=pair) as live:
            self.assertEqual(process.projection(b"op", host, {}), rows)
            live.assert_called_once_with(b"op", "browser", host, True, {}, worker.FINALITY["validate"])
            for key in process.FLAGS:
                with self.subTest(key=key), self.assertRaisesRegex(ValueError, "missing Chrome"):
                    process.projection(b"op", {**host, key: 1}, {})
