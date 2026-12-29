"""Offline validation of public PairWitness Node and browser evidence."""
from copy import deepcopy
from hashlib import sha256
from pathlib import Path
import runpy
import unittest

ROOT = Path(__file__).resolve().parents[1]
CHECK = runpy.run_path(str(ROOT / "scripts/proofs/sdk_pair_host_evidence.py"))
AUDIT = CHECK["AUDIT"]
FIELDS = CHECK["FIELDS"]
GENESIS = AUDIT["GENESIS"]
PENDING = runpy.run_path(str(ROOT / "tests/pending_inputs.py"))
PENDING["pair_inputs"](CHECK["REPLAY"])
PENDING["pair_inputs"](CHECK["PUBLIC_AUDIT"])
PINNED_STATES = CHECK["retained_runs"]()[2]
RETAINED_AUDIT = ROOT / "docs/development/sdk-pair-witness-audit.json"
RETAINED_AUDIT_PIN = runpy.run_path(str(ROOT / "scripts/record_pins.py"))["pins_of"]("pairs")["sdk-pair-witness-audit"]


def digest(number):
    return f"{number:064x}"


def host_report(seed, browser=False):
    deployment = {
        "event": "Deploy", "transactionId": digest(seed + 1), "contractAddress": digest(seed + 2),
        "height": "2", "finalizedHeight": "2", "blockHash": digest(seed + 3),
        "finalizedHash": digest(seed + 3), "extrinsicHash": digest(seed + 4), "extrinsicIndex": 0,
        "contractStateSha256": PINNED_STATES["Deploy"],
    }
    call = {
        "event": "Call", "transactionId": digest(seed + 5), "contractAddress": digest(seed + 2),
        "height": "3", "finalizedHeight": "3", "blockHash": digest(seed + 6),
        "finalizedHash": digest(seed + 6), "extrinsicHash": digest(seed + 7), "extrinsicIndex": 1,
        "contractStateSha256": PINNED_STATES["Call"],
    }
    deployment["contractStateBytes"] = 1486
    call["contractStateBytes"] = 1486
    report = {"deployment": deployment, "call": call, "broadcasts": 1, "recoveries": 1}
    if browser:
        report.update(passed=True, workerRestarted=True)
    return report


START = {"height": "1", "blockHash": digest(9000)}


class PairHostEvidenceTest(unittest.TestCase):
    def test_pending_call_cannot_qualify_under_a_changed_registry(self):
        current = runpy.run_path(str(ROOT / "scripts/proofs/sdk_pair_host_evidence.py"))
        saved = PENDING["historical_receipt"]("sdk-pair-witness-call")
        if saved and saved["registrySha256"] != current["REPLAY"]["SDK"]["registry_pin"]:
            with self.assertRaisesRegex(ValueError, "wrong retained PairWitness scope"):
                current["retained_runs"]()
        else:
            self.assertEqual(current["retained_runs"]()[2], PINNED_STATES)

    def test_accepts_node_and_browser_and_returns_closed_public_projection(self):
        node = CHECK["validate_host"](host_report(100), False, START)
        browser = CHECK["validate_host"](host_report(200, browser=True), True, START)
        self.assertEqual(set(node), {"deployment", "call"})
        self.assertEqual(set(node["deployment"]), FIELDS)
        self.assertEqual(set(browser["call"]), FIELDS)
        self.assertNotIn("contractStateBytes", node["deployment"])
        CHECK["validate_distinct"]([node, browser])

    def test_requires_state_lengths_and_rejects_private_extras(self):
        CHECK["validate_host"](host_report(100), False, START)
        missing_size = host_report(100)
        missing_size["call"].pop("contractStateBytes")
        with self.assertRaisesRegex(ValueError, "receipt fields"):
            CHECK["validate_host"](missing_size, False, START)
        report = host_report(100)
        report["privateRevision"] = "r2"
        with self.assertRaisesRegex(ValueError, "host fields"):
            CHECK["validate_host"](report, False, START)

    def test_retained_audit_bytes_match_signed_off_pin(self):
        self.assertEqual(sha256(RETAINED_AUDIT.read_bytes()).hexdigest(), RETAINED_AUDIT_PIN)

    def test_rejects_bad_host_counts_flags_rows_and_lengths(self):
        shared = "invalid ScalarWitness finality evidence"
        changes = (
            (lambda report: report.update(broadcasts=True), "broadcast count"),
            (lambda report: report.update(broadcasts=2), "broadcast count"),
            (lambda report: report.update(broadcasts=0), "broadcast count"),
            (lambda report: report.update(recoveries=True), "recovery count"),
            (lambda report: report.update(workerRestarted=False), "browser restart"),
            (lambda report: report.update(workerRestarted=1), "browser restart"),
            (lambda report: report.update(recoveries=0), "recovery count"),
            (
                lambda report: report["deployment"].update(contractStateBytes=True),
                "contract state length",
            ),
            (
                lambda report: report["call"].update(contractStateBytes=1483),
                "contract state length",
            ),
            (lambda report: report["deployment"].update(event="Call"), shared + ": receipt event$"),
            (lambda report: report["call"].update(contractStateSha256="f" * 64), shared + ": state digest$"),
            (
                lambda report: report["call"].update(contractAddress=digest(999)),
                "deployment and call order",
            ),
            (lambda report: report["call"].update(height="2"), shared + ": finalized block hash$"),
            (lambda report: report.update(passed=1), "browser restart"),
        )
        for edit, text in changes:
            with self.subTest(edit=edit):
                report = host_report(100, browser=True)
                CHECK["validate_host"](report, True, START)
                edit(report)
                with self.assertRaisesRegex(ValueError, text):
                    CHECK["validate_host"](report, True, START)

    def test_rejects_start_and_browser_scope_changes(self):
        report = host_report(100, browser=True)
        CHECK["validate_host"](report, True, START)
        with self.assertRaisesRegex(ValueError, "invalid ScalarWitness finality evidence: deployment before or at start$"):
            CHECK["validate_host"](report, True, {"height": "3", "blockHash": digest(100 + 3)})
        with self.assertRaisesRegex(ValueError, "host fields"):
            CHECK["validate_host"](report, False, START)
        report.pop("workerRestarted")
        with self.assertRaisesRegex(ValueError, "host fields"):
            CHECK["validate_host"](report, True, START)

    def test_distinctness_covers_host_and_both_retained_native_runs(self):
        node = CHECK["validate_host"](host_report(100), False, START)
        browser = CHECK["validate_host"](host_report(200, browser=True), True, START)
        CHECK["validate_distinct"]([node, browser])
        for field, text in (
            (
                "contractAddress",
                "invalid PairWitness host evidence: reused contract address across pairs",
            ),
            ("transactionId", "invalid ScalarWitness finality evidence: reused transaction$"),
            ("extrinsicHash", "invalid ScalarWitness finality evidence: reused extrinsic$"),
            ("blockHash", "invalid ScalarWitness finality evidence: reused block$"),
        ):
            with self.subTest(field=field):
                changed = deepcopy(browser)
                changed["deployment"][field] = node["deployment"][field]
                if field == "contractAddress":
                    changed["call"][field] = changed["deployment"][field]
                if field in ("blockHash",):
                    changed["deployment"]["finalizedHash"] = changed["deployment"][field]
                with self.assertRaisesRegex(ValueError, text):
                    CHECK["validate_distinct"]([node, changed])

        native, audited, _, _ = CHECK["retained_runs"]()
        for prior in (native, audited):
            changed = deepcopy(node)
            changed["deployment"] = deepcopy(prior["deployment"])
            changed["call"] = deepcopy(prior["call"])
            with self.assertRaisesRegex(ValueError, "reused contract address across pairs"):
                CHECK["validate_distinct"]([changed])

    def test_rejects_non_list_and_unprojected_pairs(self):
        with self.assertRaisesRegex(ValueError, "pairs must be a list"):
            CHECK["validate_distinct"]((host_report(100),))
        with self.assertRaisesRegex(ValueError, "pair fields"):
            CHECK["validate_distinct"]([host_report(100)])


if __name__ == "__main__":
    unittest.main()
