"""Compare the retained public subject with synthetic SDK receipt reports."""

from copy import deepcopy
from hashlib import sha256
import json
from pathlib import Path
import runpy
import sys
import unittest


ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts/proofs"))
try:
    READER = runpy.run_path(str(ROOT / "scripts/proofs/check-private-claim-evidence-join.py"))
finally:
    sys.path.pop(0)
RECEIPT = runpy.run_path(str(ROOT / "tests/test_private_claim_receipt_report.py"))
PROOF = runpy.run_path(str(ROOT / "tests/test_private_claim_host_reader.py"))


class EvidenceJoinTest(unittest.TestCase):
    def setUp(self):
        fixture = RECEIPT["ReportTest"]()
        fixture.setUp()
        self.receipts = fixture.report
        self.proofs = PROOF["synthetic"]()
        self.deployment_raw = (ROOT / "tests/private-claim-current.json").read_bytes()
        self.deployment = json.loads(self.deployment_raw)

    def compare(self, *, receipts=None, proofs=None, deployment=None, **overrides):
        receipt_bytes = json.dumps(self.receipts if receipts is None else receipts).encode()
        proof_bytes = json.dumps(self.proofs if proofs is None else proofs).encode()
        deployment_bytes = self.deployment_raw if deployment is None else deployment
        pins = {
            "receipt_pin": sha256(receipt_bytes).hexdigest(),
            "proof_pin": sha256(proof_bytes).hexdigest(),
            "deployment_pin": sha256(deployment_bytes).hexdigest(),
            "receipt_mode": "both", "proof_mode": "all", "auditor_pin": RECEIPT["AUDITOR"],
            "binary_pins": RECEIPT["BINARIES"], "proof_android_pin": PROOF["AAR"],
        }
        return READER["join"](receipt_bytes, proof_bytes, deployment_bytes, **(pins | overrides))

    def test_compares_only_overlapping_hosts_and_preserves_scope(self):
        result = self.compare()
        self.assertEqual(result["comparedHosts"].keys(), {"swift", "android"})
        self.assertEqual(result["offlineProofHosts"], ["android", "cpp", "rust", "swift"])
        self.assertEqual(result["profile"], self.deployment["specification"]["policy"]["profile"])
        self.assertEqual(result["checkedReceipts"], 4)
        self.assertEqual(result["publicStateSha256"], {
            row["event"]: row["contractStateSha256"] for row in self.deployment["audit"]["observations"]
        })
        for host, item in result["comparedHosts"].items():
            self.assertEqual(item["offlineProof"]["verification"], "SDK self-verification")
            self.assertIs(item["offlineProof"]["submitted"], False)
            self.assertEqual(item["receiptRun"]["mode"], "disposableDevelopmentReplay")
            self.assertEqual(item["receiptRun"]["receiptCount"], 2)
            self.assertEqual(item["offlineProof"]["binaries"], self.proofs["hosts"][host]["binaries"])
            self.assertEqual(item["receiptRun"]["binaries"], self.receipts["hosts"][host]["binaries"])
        for key in ("liveNodeInvoked", "proofsReverified", "statementEquivalenceChecked",
                    "sharedBinaryIdentityChecked", "releaseApproved"):
            self.assertIs(result[key], False)

    def test_single_host_receipts_compare_against_broader_offline_proofs(self):
        for host, row in self.receipts["hosts"].items():
            with self.subTest(host=host):
                receipt = self.receipts | {"hosts": {host: row}}
                result = self.compare(receipts=receipt, receipt_mode=host, binary_pins=row["binaries"])
                self.assertEqual(result["comparedHosts"].keys(), {host})
                self.assertEqual(result["checkedReceipts"], 2)

    def test_requires_independent_input_pins(self):
        for field in ("receipt_pin", "proof_pin", "deployment_pin"):
            with self.subTest(field=field), self.assertRaises(ValueError):
                self.compare(**{field: sha256(field.encode()).hexdigest()})

    def test_rejects_archived_address_and_receipts_even_with_new_receipt_pin(self):
        archive = self.deployment["audit"]
        for field in ("transactionId", "extrinsicHash", "contractAddress"):
            with self.subTest(field=field):
                report = deepcopy(self.receipts)
                pair = report["hosts"]["swift"]["receipts"]
                if field == "contractAddress":
                    for row in pair.values():
                        row[field] = archive["address"]
                else:
                    pair["call"][field] = archive["observations"][1][field]
                with self.assertRaises(ValueError):
                    self.compare(receipts=report)

    def test_rejects_identity_reuse_across_hosts_and_events(self):
        for field in ("transactionId", "extrinsicHash", "intentId"):
            with self.subTest(field=field):
                report = deepcopy(self.receipts)
                swift = report["hosts"]["swift"]["receipts"]
                android = report["hosts"]["android"]["receipts"]
                android["call"][field] = swift["deployment"][field]
                # Both pairs are individually valid with freshly measured report pins.
                for host, row in report["hosts"].items():
                    single = report | {"hosts": {host: row}}
                    reviewed = self.compare(receipts=single, receipt_mode=host, binary_pins=row["binaries"])
                    self.assertEqual(reviewed["checkedReceipts"], 2)
                with self.assertRaises(ValueError):
                    self.compare(receipts=report)

    def test_rejects_nonoverlap_and_crossed_evidence_scope(self):
        receipts = deepcopy(self.receipts)
        del receipts["hosts"]["swift"]
        offline = deepcopy(self.proofs)
        offline["hosts"] = {"swift": offline["hosts"]["swift"]}
        with self.assertRaises(ValueError):
            self.compare(receipts=receipts, proofs=offline, receipt_mode="android", proof_mode="swift",
                         binary_pins=receipts["hosts"]["android"]["binaries"], proof_android_pin=None)
        for field, value in (("profile", "other-profile"), ("newFinalityVerified", True),
                             ("releaseApproved", 1), ("deploymentSha256", "f" * 64)):
            with self.subTest(field=field):
                changed = deepcopy(self.proofs)
                changed[field] = value
                with self.assertRaises(ValueError):
                    self.compare(proofs=changed)
        changed = deepcopy(self.deployment)
        changed["audit"]["consensusLightClient"] = True
        with self.assertRaises(ValueError):
            self.compare(deployment=json.dumps(changed).encode())


if __name__ == "__main__":
    unittest.main()
