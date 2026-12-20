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
PINNED_STATES = CHECK["retained_runs"]()[2]
RETAINED_AUDIT = ROOT / "docs/development/sdk-pair-witness-audit.json"
RETAINED_AUDIT_PIN = "1658eb33d7f962688d798837deaead9bc1de3eeeb6a2885f44974a8b3aa88d2b"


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
    deployment["contractStateBytes"] = 1482
    call["contractStateBytes"] = 1482
    report = {"deployment": deployment, "call": call, "broadcasts": 1, "recoveries": 1}
    if browser:
        report.update(passed=True, workerRestarted=True)
    return report


START = {"height": "1", "blockHash": digest(9000)}


class PairHostEvidenceTest(unittest.TestCase):
    def test_accepts_node_and_browser_and_returns_closed_public_projection(self):
        node = CHECK["validate_host"](host_report(100), False, START)
        browser = CHECK["validate_host"](host_report(200, browser=True), True, START)
        self.assertEqual(set(node), {"deployment", "call"})
        self.assertEqual(set(node["deployment"]), FIELDS)
        self.assertEqual(set(browser["call"]), FIELDS)
        self.assertNotIn("contractStateBytes", node["deployment"])
        CHECK["validate_distinct"]([node, browser])

    def test_requires_state_lengths_and_rejects_private_extras(self):
        missing_size = host_report(100)
        missing_size["call"].pop("contractStateBytes")
        with self.assertRaises(ValueError):
            CHECK["validate_host"](missing_size, False, START)
        report = host_report(100)
        report["privateRevision"] = "r2"
        with self.assertRaises(ValueError):
            CHECK["validate_host"](report, False, START)

    def test_retained_audit_bytes_match_signed_off_pin(self):
        self.assertEqual(sha256(RETAINED_AUDIT.read_bytes()).hexdigest(), RETAINED_AUDIT_PIN)

    def test_rejects_bad_host_counts_flags_rows_and_lengths(self):
        changes = (
            lambda report: report.update(broadcasts=True),
            lambda report: report.update(broadcasts=2),
            lambda report: report.update(broadcasts=0),
            lambda report: report.update(recoveries=True),
            lambda report: report.update(workerRestarted=False),
            lambda report: report.update(workerRestarted=1),
            lambda report: report.update(recoveries=0),
            lambda report: report["deployment"].update(contractStateBytes=True),
            lambda report: report["call"].update(contractStateBytes=1483),
            lambda report: report["deployment"].update(event="Call"),
            lambda report: report["call"].update(contractStateSha256="f" * 64),
            lambda report: report["call"].update(contractAddress=digest(999)),
            lambda report: report["call"].update(height="2"),
            lambda report: report.update(passed=1),
        )
        for edit in changes:
            with self.subTest(edit=edit):
                report = host_report(100, browser=True)
                edit(report)
                with self.assertRaises(ValueError):
                    CHECK["validate_host"](report, True, START)

    def test_rejects_start_and_browser_scope_changes(self):
        report = host_report(100, browser=True)
        with self.assertRaises(ValueError):
            CHECK["validate_host"](report, True, {"height": "3", "blockHash": digest(100 + 3)})
        with self.assertRaises(ValueError):
            CHECK["validate_host"](report, False, START)
        report.pop("workerRestarted")
        with self.assertRaises(ValueError):
            CHECK["validate_host"](report, True, START)

    def test_distinctness_covers_host_and_both_retained_native_runs(self):
        node = CHECK["validate_host"](host_report(100), False, START)
        browser = CHECK["validate_host"](host_report(200, browser=True), True, START)
        CHECK["validate_distinct"]([node, browser])
        for field in ("contractAddress", "transactionId", "extrinsicHash", "blockHash"):
            with self.subTest(field=field):
                changed = deepcopy(browser)
                changed["deployment"][field] = node["deployment"][field]
                if field == "contractAddress":
                    changed["call"][field] = changed["deployment"][field]
                if field in ("blockHash",):
                    changed["deployment"]["finalizedHash"] = changed["deployment"][field]
                with self.assertRaises(ValueError):
                    CHECK["validate_distinct"]([node, changed])

        native, audited, _, _ = CHECK["retained_runs"]()
        for prior in (native, audited):
            changed = deepcopy(node)
            changed["deployment"] = deepcopy(prior["deployment"])
            changed["call"] = deepcopy(prior["call"])
            with self.assertRaises(ValueError):
                CHECK["validate_distinct"]([changed])

    def test_rejects_non_list_and_unprojected_pairs(self):
        with self.assertRaises(ValueError):
            CHECK["validate_distinct"]((host_report(100),))
        with self.assertRaises(ValueError):
            CHECK["validate_distinct"]([host_report(100)])


if __name__ == "__main__":
    unittest.main()
