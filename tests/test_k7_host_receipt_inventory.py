"""Check discovery and validation of the pinned K7 host receipt inventory."""
import hashlib
import json
from pathlib import Path
import runpy
import sys
import unittest
from unittest.mock import Mock, call, patch

ROOT = Path(__file__).resolve().parents[1]
SDK_TEST = ROOT / "sdk/typescript/test"
with patch.object(sys, "path", [str(SDK_TEST), *sys.path]):
    HOSTS = runpy.run_path(str(SDK_TEST / "check-k7-hosts.py"))
SDK = HOSTS["SDK"]
REPORT_DIR = Path("unused-for-inventory-tests")


class SDKReceiptReportInventory(unittest.TestCase):
    def test_complete_inventory_rejects_missing_reports_even_when_counts_shrink(self):
        reports = {name: None for name in SDK["HEAD_REPORTS"]
                   if "publicReceipts" in json.loads(SDK["head_report"](name))}
        expected = HOSTS["expected_inventory"]
        self.assertEqual(expected(reports), {"deployments": 116, "receipts": 260})
        for name in reports:
            with self.subTest(omitted=name), self.assertRaisesRegex(
                HOSTS["HISTORY"]["EvidenceError"], "incomplete SDK receipt inventory"
            ):
                expected({key: None for key in reports if key != name})
        crossed = dict(reports)
        crossed["duplicate"] = crossed.pop("recovery-repeat")
        with self.assertRaisesRegex(HOSTS["HISTORY"]["EvidenceError"], "incomplete SDK receipt inventory"):
            expected(crossed)

    def test_native_inventory_rejects_omission_and_reassigned_modes(self):
        reports = dict.fromkeys(HOSTS["RETAINED_SCENARIO_NAMES"] | {"recovery-repeat"})
        runs = HOSTS["NATIVE_RUNS"]
        for name, (file, pin, base, dropped) in list(runs.items()):
            with self.subTest(name=name), patch.dict(runs):
                del runs[name]
                with self.assertRaisesRegex(HOSTS["HISTORY"]["EvidenceError"], "incomplete native"):
                    HOSTS["expected_inventory"](reports)
                for mode in [(not base, dropped), (base, not dropped)]:
                    runs[name] = (file, pin, *mode)
                    with self.assertRaisesRegex(HOSTS["HISTORY"]["EvidenceError"], "wrong native replay mode"):
                        HOSTS["expected_inventory"](reports)

    def test_discovers_newly_pinned_receipt_report_and_skips_validated_projection(self):
        projection = SDK["head_report"]("approval")
        receipts = SDK["head_report"]("audit")
        reports = {"approval": projection, "new-receipt-audit": receipts}
        pins = {name: hashlib.sha256(raw).hexdigest() for name, raw in reports.items()}
        qualify = Mock(side_effect=lambda directory, raw, name: pins[name])
        with patch.dict(SDK, HEAD_REPORTS=pins, head_report=reports.__getitem__, check_qualification=qualify):
            discovered = HOSTS["sdk_receipt_reports"](REPORT_DIR)
        self.assertEqual(discovered, {
            "new-receipt-audit": (receipts, pins["new-receipt-audit"], json.loads(receipts)),
        })
        self.assertEqual(qualify.call_args_list, [
            call(REPORT_DIR, projection, "approval"),
            call(REPORT_DIR, receipts, "new-receipt-audit"),
        ])

    def test_requires_all_pinned_files_even_if_the_report_looks_like_a_projection(self):
        raw = b'{"finalizedHeads": {}}'
        with patch.dict(SDK, HEAD_REPORTS={"audit": SDK["HEAD_REPORTS"]["audit"]}):
            for changed in (raw, b"invalid JSON"):
                with self.subTest(changed=changed), patch.dict(SDK, head_report=lambda name: changed):
                    with self.assertRaisesRegex(ValueError, "unreviewed SDK qualification"):
                        HOSTS["sdk_receipt_reports"](REPORT_DIR)

            missing = Mock(side_effect=FileNotFoundError("missing audit"))
            with patch.dict(SDK, head_report=missing), self.assertRaises(FileNotFoundError):
                HOSTS["sdk_receipt_reports"](REPORT_DIR)
            missing.assert_called_once_with("audit")

    def test_rejects_repinning_a_receipt_report_without_its_receipts(self):
        report = json.loads(SDK["head_report"]("audit"))
        del report["publicReceipts"]
        raw = json.dumps(report).encode()
        qualification_scope = SDK["check_qualification"].__globals__
        pins = {"audit": hashlib.sha256(raw).hexdigest()}
        with (patch.dict(SDK, HEAD_REPORTS=pins, head_report=lambda name: raw),
              patch.dict(qualification_scope, HEAD_REPORTS=pins, check_live=lambda directory, rows: {})):
            with self.assertRaisesRegex(KeyError, "publicReceipts"):
                HOSTS["sdk_receipt_reports"](REPORT_DIR)


    def test_keeps_second_call_under_its_deployment_and_rejects_prior_identities(self):
        summary = json.loads(SDK["head_report"]("followup"))
        chains = HOSTS["receipt_chains"]
        distinct = HOSTS["distinct_receipts"]
        chain = list(chains(summary))
        prior = list(chains(json.loads(SDK["head_report"]("target-reuse"))))
        self.assertEqual(distinct(chain), {"deployments": 4, "receipts": 12})
        self.assertEqual(distinct(chain + prior), {"deployments": 8, "receipts": 20})
        prior_call = prior[0]["call"]
        for field in ("transactionId", "extrinsicHash", "contractAddress"):
            changed = [{role: dict(row) for role, row in pair.items()} for pair in chain]
            changed[0]["secondCall"][field] = prior_call[field]
            with self.subTest(field=field), self.assertRaises(HOSTS["HISTORY"]["EvidenceError"]):
                distinct(changed + prior)

    def test_host_join_checks_second_call_state_without_changing_the_first_pair(self):
        native, history = HOSTS["HISTORY"]["review"]()
        edition = HOSTS["EDITION"]
        record = json.loads(edition["RECORD"].read_bytes())
        summary = json.loads(SDK["head_report"]("followup"))
        operation = SDK["replay_rows"](summary["finalizedHeads"])[0]["operationProfile"]
        join = HOSTS["join"]
        result = join(history, native, operation, record, summary)
        self.assertEqual(result["state"], history["state"])
        first = summary["publicReceipts"]["normal"]["node"]["call"]
        summary["followupReceipts"]["normal"]["node"]["contractStateSha256"] = first["contractStateSha256"]
        with self.assertRaisesRegex(HOSTS["HISTORY"]["EvidenceError"], "changed follow-up public state"):
            join(history, native, operation, record, summary)


    def test_call_host_second_call_is_distinct_from_prior_followup_receipts(self):
        current, previous = [
            list(HOSTS["receipt_chains"](json.loads(SDK["head_report"](name))))
            for name in ("call-host", "followup")
        ]
        distinct = HOSTS["distinct_receipts"]
        self.assertEqual(distinct(current + previous), {"deployments": 8, "receipts": 24})
        for field in ("transactionId", "extrinsicHash"):
            crossed = [{role: dict(row) for role, row in chain.items()} for chain in current]
            crossed[0]["secondCall"][field] = previous[1]["secondCall"][field]
            with self.subTest(field=field), self.assertRaises(HOSTS["HISTORY"]["EvidenceError"]):
                distinct(crossed + previous)


    def test_interrupted_dropped_second_receipt_extends_the_existing_inventory(self):
        current, previous = (
            json.loads(SDK["head_report"](name)) for name in ("interrupted", "call-host")
        )
        chains = HOSTS["receipt_chains"]
        distinct = HOSTS["distinct_receipts"]
        self.assertEqual(distinct(list(chains(current)) + list(chains(previous))),
                         {"deployments": 8, "receipts": 24})
        for field in ("transactionId", "extrinsicHash"):
            changed = json.loads(SDK["head_report"]("interrupted"))
            receipt = changed["followupReceipts"]["dropped"]["node"]
            receipt[field] = previous["followupReceipts"]["dropped"]["browser"][field]
            with self.subTest(field=field), self.assertRaises(HOSTS["HISTORY"]["EvidenceError"]):
                distinct(list(chains(changed)) + list(chains(previous)))


    def test_process_dropped_second_call_keeps_distinct_receipt_identities(self):
        current, previous = (
            json.loads(SDK["head_report"](name)) for name in ("process", "interrupted")
        )
        chains = HOSTS["receipt_chains"]
        distinct = HOSTS["distinct_receipts"]
        self.assertEqual(distinct(list(chains(current)) + list(chains(previous))),
                         {"deployments": 8, "receipts": 24})
        for field in ("transactionId", "extrinsicHash"):
            changed = json.loads(SDK["head_report"]("process"))
            changed["followupReceipts"]["dropped"]["node"][field] = (
                previous["followupReceipts"]["dropped"]["node"][field]
            )
            with self.subTest(field=field), self.assertRaises(HOSTS["HISTORY"]["EvidenceError"]):
                distinct(list(chains(changed)) + list(chains(previous)))


if __name__ == "__main__":
    unittest.main()
