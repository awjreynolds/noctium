"""Check how the named PairResult runner uses the live receipt auditor."""
from contextlib import nullcontext
from copy import deepcopy
import json
from pathlib import Path
import unittest
from unittest.mock import Mock, call, patch

import replay_pair_results as runner


class PairResultAudit(unittest.TestCase):
    def setUp(self):
        profile = runner.ROOT / "docs/development/sdk-pair-result-recovery.json"
        self.records = json.loads(profile.read_bytes())
        self.work, self.target = Path("scratch"), Path("target")
        self.endpoint = runner.AUDIT["ENDPOINT"]

    def live(self, row, browser, recovery, checks):
        with patch.dict(runner.COUNTER["CHAIN"],
                        disposable_node=lambda *args, **kwargs: nullcontext(self.endpoint)), \
                patch.dict(runner.AUDIT, capture_start=lambda endpoint: row["start"]), \
                patch.object(runner, "host", return_value=deepcopy(row["report"])) as host, \
                patch.dict(runner.COUNTER, check_chain=checks.chain), \
                patch.dict(runner.PAIR, audit_pair=checks.audit):
            result = runner.live(self.work, self.target, browser, recovery=recovery)
            host.assert_called_once_with(self.work, self.target, self.endpoint, browser, recovery=recovery)
            return result

    def test_both_hosts_check_chain_and_audit_receipts_in_each_mode(self):
        for mode, record in self.records.items():
            for name in ("node", "browser"):
                with self.subTest(mode=mode, host=name):
                    row = record[name]
                    deployment, invocation = row["report"]["deployment"], row["report"]["call"]
                    pair = {"deployment": deployment.copy(), "call": invocation.copy()}
                    for receipt in pair.values():
                        del receipt["contractStateBytes"]
                    checks = Mock()

                    self.assertEqual(self.live(row, name == "browser", mode == "recovery", checks), (row, pair))
                    self.assertEqual(checks.mock_calls, [
                        call.chain([deployment, invocation], row["start"]),
                        call.audit(self.target / "examples/sdk_pair_result_receipt_audit", self.endpoint,
                                   self.work / "pair-web/srs", pair),
                    ])

    def test_chain_rejection_stops_the_replay_before_the_audit(self):
        checks = Mock()
        checks.chain.side_effect = ValueError("chain rejected")

        with self.assertRaisesRegex(ValueError, "chain rejected"):
            self.live(self.records["uninterrupted"]["node"], False, False, checks)
        checks.audit.assert_not_called()

    def test_audit_rejection_stops_the_replay(self):
        checks = Mock()
        checks.audit.side_effect = ValueError("receipt rejected")

        with self.assertRaisesRegex(ValueError, "receipt rejected"):
            self.live(self.records["recovery"]["browser"], True, True, checks)


class RetainedAudit(unittest.TestCase):
    def setUp(self):
        import check_pair_result_audit as audit
        self.audit = audit
        self.raw = audit.RECORD.read_bytes()
        self.record = json.loads(self.raw)

    def reject(self, record):
        raw = (json.dumps(record, sort_keys=True, indent=2) + "\n").encode()
        with self.assertRaises(ValueError):
            self.audit.review(raw, runner.build.sha(raw))

    def test_reviewed_public_record(self):
        self.assertEqual(self.audit.review(self.raw, self.audit.PIN), {
            "auditedCalls": 4, "distinctDeployments": 10, "distinctReceipts": 20,
            "liveLedgerRun": False, "recordSha256": self.audit.PIN, "releaseCredit": False})
        with self.assertRaisesRegex(ValueError, "unreviewed"):
            self.audit.review(self.raw, "0" * 64)
        # Even a newly supplied digest must not permit duplicate keys.
        duplicate = self.raw.replace(b'{', b'{"recovery":{},', 1)
        with self.assertRaisesRegex(ValueError, "noncanonical"):
            self.audit.review(duplicate, runner.build.sha(duplicate))

    def test_build_and_private_fields(self):
        for key, value in (("archiveSha256", "c" * 64), ("auditorSha256", "b" * 64),
                           ("releaseCredit", 0), ("schemaVersion", True), ("clientSha256", "f" * 64)):
            with self.subTest(key=key):
                record = deepcopy(self.record)
                record["recovery"][key] = value
                self.reject(record)
        for key in ("result", "journal"):
            record = deepcopy(self.record)
            record["uninterrupted"]["node"]["report"][key] = {}
            self.reject(record)

    def test_reused_address_or_receipt_across_editions(self):
        prior, _ = self.audit.previous()
        original = prior["node"]["report"]
        for key in ("contractAddress", "transactionId", "extrinsicHash"):
            record = deepcopy(self.record)
            report = record["recovery"]["browser"]["report"]
            report["call"][key] = original["call"][key]
            if key == "contractAddress":
                report["deployment"][key] = original["call"][key]
            with self.subTest(key=key):
                self.reject(record)
