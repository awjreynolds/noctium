"""Offline tests for the retained Node process termination replay."""

from copy import deepcopy
import json
from pathlib import Path
import runpy
import sys
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
SDK_TEST = ROOT / "sdk/typescript/test"
with patch.object(sys, "path", [str(SDK_TEST), *sys.path]):
    import replay_corpus as corpus
    from replay_build import compare_build
    HOSTS = runpy.run_path(str(SDK_TEST / "check-k7-hosts.py"))

SDK = HOSTS["SDK"]


class RetainedCrashReport(unittest.TestCase):
    def setUp(self):
        self.crash, self.process = (
            json.loads(SDK["head_report"](name)) for name in (corpus.CRASH_NAME, corpus.PROCESS_NAME)
        )

    def test_crash_has_its_own_retained_build_and_requires_boolean_termination(self):
        self.assertEqual(self.crash.keys() - self.process.keys(), {corpus.CRASH_CLAIM})
        live_workers = dict.fromkeys(corpus.REPLAY_WORKERS, "0" * 64)
        read_guard = {key: corpus.EDITION["READ_GUARD_" + key] for key in ("RECORD", "RECORD_PIN")}
        with patch.dict(corpus.REPLAY_WORKERS, live_workers), patch.dict(corpus.EDITION, read_guard):
            name, fields = corpus.retained_receipt_scenario(self.crash)
            self.assertEqual(name, corpus.CRASH_NAME)
            self.assertIs(fields[corpus.CRASH_CLAIM], True)
        for value in (False, 1, "true", None):
            with self.subTest(value=value), self.assertRaises(ValueError):
                corpus.retained_receipt_fields({**self.crash, corpus.CRASH_CLAIM: value})
        missing = {k: v for k, v in self.crash.items() if k != corpus.CRASH_CLAIM}
        with self.assertRaises(ValueError):
            corpus.retained_receipt_fields(missing)
        for name, summary in ((corpus.CRASH_NAME, self.process), (corpus.PROCESS_NAME, self.crash)):
            with self.subTest(expected=name), self.assertRaises(ValueError):
                corpus.retained_receipt_fields(summary, expected=name)

    def test_native_audit_requires_the_exact_crash_pin(self):
        native = runpy.run_path(str(ROOT / "scripts/proofs/check-native-k7-audit.py"))
        _, profile, rows = native["subject"]()
        auditor = self.crash["buildSha256"]["receiptAuditor"]
        pin = SDK["HEAD_REPORTS"][corpus.CRASH_NAME]
        pairs = native["sdk_pairs"](self.crash, auditor, profile, deepcopy(rows), pin=pin)
        self.assertEqual(len(pairs), 4)
        self.assertTrue(all(set(chain) == {"deployment", "call", "secondCall"} for chain in pairs))
        for wrong in (None, SDK["HEAD_REPORTS"][corpus.PROCESS_NAME]):
            with self.subTest(pin=wrong), self.assertRaises(ValueError):
                native["sdk_pairs"](self.crash, auditor, profile, deepcopy(rows), pin=wrong)
        changed = dict(self.crash, unexpectedDiagnostic=True)
        with self.assertRaises(ValueError):
            native["sdk_pairs"](changed, auditor, profile, deepcopy(rows), pin=pin)

    def test_matches_fresh_native_recovery_only_to_the_reviewed_sdk_run(self):
        verify = HOSTS["native_controls"]
        raw = SDK["head_report"](corpus.CRASH_NAME)
        pin = SDK["HEAD_REPORTS"][corpus.CRASH_NAME]
        result = verify(raw, pin, sdk_name=corpus.CRASH_NAME)
        self.assertEqual(result["nativeHosts"], ["cpp", "rust"])
        self.assertEqual((result["comparedDeployments"], result["comparedReceipts"]), (6, 16))
        self.assertFalse(result["releaseApproved"])
        self.assertEqual(result["nativeAuditSha256"], HOSTS["NATIVE_RUNS"][corpus.CRASH_NAME][1])
        self.assertEqual(result["sdkAuditSha256"], pin)
        for other in (corpus.PROCESS_NAME, "audit"):
            with self.subTest(other=other), self.assertRaises(HOSTS["HISTORY"]["EvidenceError"]):
                verify(SDK["head_report"](other), SDK["HEAD_REPORTS"][other], sdk_name=corpus.CRASH_NAME)
        with patch.dict(HOSTS["NATIVE_RUNS"], {corpus.CRASH_NAME: HOSTS["NATIVE_RUNS"]["audit"]}):
            with self.assertRaises(ValueError):
                verify(raw, pin, sdk_name=corpus.CRASH_NAME)

    def test_crash_reports_keep_separate_native_sdk_and_k7_evidence(self):
        names = (corpus.CRASH_NAME, corpus.MAP_CRASH_NAME, corpus.PROCESSOR_CRASH_NAME, corpus.NAMED_CRASH_NAME)
        raw_reports = {name: SDK["head_report"](name) for name in names}
        reports = {name: json.loads(raw) for name, raw in raw_reports.items()}
        self.assertNotEqual(reports[corpus.MAP_CRASH_NAME]["buildSha256"]["archive"],
                            self.crash["buildSha256"]["archive"])
        native = runpy.run_path(str(ROOT / "scripts/proofs/check-native-k7-audit.py"))
        _, profile, rows = native["subject"]()
        check_comparison = SDK["check_k7_comparison"]
        for name in (corpus.MAP_CRASH_NAME, corpus.PROCESSOR_CRASH_NAME, corpus.NAMED_CRASH_NAME):
            with self.subTest(name=name):
                raw, pin, current = raw_reports[name], SDK["HEAD_REPORTS"][name], reports[name]
                build = current["buildSha256"]
                result = HOSTS["native_controls"](raw, pin, sdk_name=name)
                self.assertEqual((result["comparedDeployments"], result["comparedReceipts"]), (6, 16))
                self.assertEqual(result["nativeAuditSha256"], HOSTS["NATIVE_RUNS"][name][1])
                self.assertEqual(result["sdkAuditSha256"], pin)
                self.assertFalse(result["releaseApproved"])
                check_comparison(build, SDK["K7_REPORTS"][name][0].read_bytes(), name)

                for other in reports.keys() - {name}:
                    with self.subTest(other=other):
                        other_build = reports[other]["buildSha256"]
                        self.assertNotEqual(build, other_build)
                        with self.assertRaises(HOSTS["HISTORY"]["EvidenceError"]):
                            HOSTS["native_controls"](raw, pin, sdk_name=other)
                        with self.assertRaises(ValueError):
                            native["sdk_pairs"](current, build["receiptAuditor"], profile, deepcopy(rows),
                                                pin=SDK["HEAD_REPORTS"][other])
                        with self.assertRaises(ValueError):
                            check_comparison(other_build, SDK["K7_REPORTS"][name][0].read_bytes(), name)
                        with self.assertRaises(ValueError):
                            check_comparison(build, SDK["K7_REPORTS"][other][0].read_bytes(), other)

        for name, wrong in ((corpus.MAP_CRASH_NAME, corpus.CRASH_NAME),
                            (corpus.PROCESSOR_CRASH_NAME, corpus.MAP_CRASH_NAME),
                            (corpus.NAMED_CRASH_NAME, corpus.PROCESSOR_CRASH_NAME)):
            with self.subTest(name=name, wrong_native=wrong), patch.dict(
                HOSTS["NATIVE_RUNS"], {name: HOSTS["NATIVE_RUNS"][wrong]}
            ):
                with self.assertRaisesRegex(ValueError, "invalid retained K7 audit"):
                    HOSTS["native_controls"](raw_reports[name], SDK["HEAD_REPORTS"][name], sdk_name=name)

        chains = HOSTS["receipt_chains"]
        all_chains = [chain for report in reports.values() for chain in chains(report)]
        self.assertEqual(HOSTS["distinct_receipts"](all_chains), {"deployments": 16, "receipts": 48})

    def test_second_call_receipts_are_distinct_from_process_replay(self):
        chains = HOSTS["receipt_chains"]
        distinct = HOSTS["distinct_receipts"]
        combined = [*chains(self.crash), *chains(self.process)]
        self.assertEqual(distinct(combined), {"deployments": 8, "receipts": 24})
        original = self.process["followupReceipts"]["dropped"]["node"]
        for field in ("transactionId", "extrinsicHash"):
            changed = deepcopy(self.crash)
            changed["followupReceipts"]["dropped"]["node"][field] = original[field]
            with self.subTest(field=field), self.assertRaises(HOSTS["HISTORY"]["EvidenceError"]):
                distinct([*chains(changed), *chains(self.process)])

    def test_explicit_process_build_comparison_preserves_the_historical_report(self):
        build, protocols, versions = (
            self.process[key] for key in ("buildSha256", "protocolVersions", "toolVersions")
        )
        rows = json.loads(SDK["RECORD"].read_bytes())
        operation = json.dumps(rows[0]["operationProfile"], separators=(",", ":")).encode()
        result = compare_build(build, protocols, versions, operation, name=corpus.PROCESS_NAME)
        self.assertEqual(result["recordSha256"], SDK["HEAD_REPORTS"][corpus.PROCESS_NAME])


if __name__ == "__main__":
    unittest.main()
