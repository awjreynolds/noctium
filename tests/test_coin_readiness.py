from copy import deepcopy
from contextlib import redirect_stdout
import importlib
import io
import json
import os
from pathlib import Path
import sys
import tempfile
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts/localnet10"))
sys.path.insert(0, str(ROOT / "scripts"))
readiness = importlib.import_module("coin_readiness")
identity = importlib.import_module("execution_identity")
FIELDS = identity.FIELDS
PAYLOAD = identity.PAYLOAD


class CoinReadinessTests(unittest.TestCase):
    def setUp(self):
        self.retained = json.loads((ROOT / readiness.RECORD).read_bytes())
        self.record = deepcopy(self.retained)
        self.directory = tempfile.TemporaryDirectory()
        self.addCleanup(self.directory.cleanup)
        self.compiled = Path(self.directory.name) / "compiled"
        self.compiled.mkdir()
        for label in sorted(readiness.EXPECTED_LABELS):
            for extension, field in ((".zkir", "circuits"), (".impact.json", "impacts")):
                path = self.compiled / f"{label}{extension}"
                path.write_bytes(f"{label}{extension}".encode())
                self.record[field][label] = readiness.sha256(path.read_bytes())

    def fresh_inputs(self):
        values = dict.fromkeys(FIELDS, "a" * 64)
        values["compiler"] = self.record["compilerDigest"]
        values["runtimeBinary"] = "b" * 64
        values["sourceClosure"] = readiness.digest_files([readiness.SOURCE])
        values["nodeImage"] = readiness.sha256(readiness.node_image().encode())
        values["genesis"] = self.record["genesis"].removeprefix("0x")
        values["bundles"] = {
            label: dict.fromkeys(PAYLOAD, "c" * 64)
            for label in readiness.EXPECTED_LABELS
        }
        for label in readiness.EXPECTED_LABELS:
            values["bundles"][label]["circuit"] = self.record["circuits"][label]
            values["bundles"][label]["plan"] = self.record["impacts"][label]
        return values

    def sealed_record(self):
        return readiness.seal(self.record, self.fresh_inputs())

    def test_coin_readback_recomputes_the_sealed_driver(self):
        import native_220_receipts as receipts
        from localnet10.coin_citations import INPUTS

        root = self.compiled.parent
        parameters = root / "params"
        parameters.mkdir()
        (parameters / "bls_midnight_2p9").write_bytes(b"srs")
        for name in (*readiness.DRIVERS, readiness.PROFILE, readiness.SOURCE, "runtime/Cargo.lock",
                     "runtime/Cargo.toml", "midnight-releases.json", "lean-toolchain"):
            (root / name).parent.mkdir(parents=True, exist_ok=True)
            (root / name).write_bytes((ROOT / name).read_bytes())
        self.enterContext(patch("subprocess.check_output", return_value="test version"))
        with patch.dict(os.environ, NOCTIUM_L10_PROOF_CACHE=str(parameters)), patch.object(
                receipts, "compiler_digest", return_value=self.record["compilerDigest"]):
            current = self.fresh_inputs() | readiness.checkout_inputs(root, parameters)
            for name, data in ((INPUTS, current), (readiness.RECORD, readiness.seal(self.record, current))):
                (root / name).parent.mkdir(parents=True, exist_ok=True)
                (root / name).write_text(json.dumps(data))

            def check():
                return receipts.check_execution(root, readiness.RECORD, {"state": "identical"}, runner=object())

            self.assertEqual(check()["execution"], current)
            driver = root / "scripts/localnet10/coins.mjs"
            driver.write_bytes(driver.read_bytes() + b" ")
            self.assertEqual(check()["state"], "missing or stale coin execution inputs")

    def test_current_v2_receipt_has_required_coverage_and_valid_identity_if_present(self):
        readiness.validate_coverage(self.retained)
        if "execution" in self.retained:
            readiness.verify_seal(self.retained)

    def test_exact_emissions_match_all_24_operations(self):
        self.assertEqual(readiness.check_emitted_files(self.record, self.compiled), 24)

    def test_changed_circuit_and_plan_refuse_reuse(self):
        for label, extension in (("CoinClaims.credit", ".zkir"), ("CoinClaims.credit", ".impact.json")):
            with self.subTest(label=label, extension=extension):
                path = self.compiled / f"{label}{extension}"
                original = path.read_bytes()
                path.write_bytes(original + b" changed")
                with self.assertRaisesRegex(ValueError, "fresh circuit or plan differs"):
                    readiness.check_emitted_files(self.record, self.compiled)
                path.write_bytes(original)

    def test_missing_and_unlisted_emissions_refuse_reuse(self):
        missing = self.compiled / "CoinClaims.credit.zkir"
        saved = missing.read_bytes()
        missing.unlink()
        with self.assertRaisesRegex(ValueError, "file set differs"):
            readiness.check_emitted_files(self.record, self.compiled)
        missing.write_bytes(saved)
        (self.compiled / "Extra.unknown.zkir").write_bytes(b"extra")
        with self.assertRaisesRegex(ValueError, "file set differs"):
            readiness.check_emitted_files(self.record, self.compiled)

    def test_all_qualifying_rows_need_fully_applied_calls(self):
        self.assertEqual(readiness.REQUIRED_ROWS["C-STDLIB-CREATEZSWAPINPUT"],
                         ["payAndReceive", "through"])
        readiness.validate_candidate_rows(self.record["calls"])
        for row, entries in readiness.REQUIRED_ROWS.items():
            for entry in entries:
                with self.subTest(row=row, entry=entry):
                    changed = deepcopy(self.record)
                    for selected in changed["calls"]:
                        if (selected["contract"], selected["operation"]) == (
                                readiness.OPERATION_CONTRACT[entry], entry):
                            selected["result"] = "applied before the checkpoint only"
                    with self.assertRaisesRegex(ValueError, row):
                        readiness.validate_candidate_row(changed["calls"], row)

    def test_partial_controls_and_refusals_are_required(self):
        record = deepcopy(self.record)
        record["calls"] = [call for call in record["calls"] if call["operation"] != "readBack"]
        with self.assertRaisesRegex(ValueError, "31 calls"):
            readiness.validate_coverage(record)
        record = deepcopy(self.record)
        record["refusals"].pop()
        with self.assertRaisesRegex(ValueError, "17 refusal"):
            readiness.validate_coverage(record)
        record = deepcopy(self.record)
        record["refusals"][0]["contractStateAndCoins"] = "changed"
        with self.assertRaisesRegex(ValueError, "unchanged-state"):
            readiness.validate_coverage(record)

    def test_both_partial_controls_are_not_counted_as_full_calls(self):
        record = deepcopy(self.record)
        partial = [call for call in record["calls"] if call["result"] in readiness.CHECKPOINT_RESULTS]
        self.assertEqual({call["operation"] for call in partial}, {"twoParts", "readBack"})
        self.assertTrue(all(call["finality"] and call["nodeReason"] for call in partial))
        partial[0]["result"] = "applied"
        with self.assertRaisesRegex(ValueError, "partial checkpoint controls"):
            readiness.validate_coverage(record)

    def test_two_payment_legs_must_share_one_transaction(self):
        record = deepcopy(self.record)
        pass_on = next(call for call in record["calls"] if call["contract"] == "CoinRelay")
        pass_on["finality"]["transactionId"] = "f" * 64
        with self.assertRaisesRegex(ValueError, "both payment legs"):
            readiness.validate_coverage(record)

    def test_reuse_uses_the_shared_exact_identity_function(self):
        record = self.sealed_record()
        current = deepcopy(record["execution"]["inputs"])
        message = readiness.check_reuse(record, current)
        self.assertEqual(message, f"run reused, made on compiler {record['compilerDigest']}; the present compiler emits the same bytes")
        current["compiler"] = "d" * 64
        self.assertEqual(readiness.check_reuse(record, current), message)
        for key in FIELDS - {"compiler", "bundles"}:
            changed = deepcopy(record["execution"]["inputs"])
            changed[key] = "e" * 64
            with self.subTest(key=key):
                self.assertIsNone(readiness.check_reuse(record, changed))
        for label in readiness.EXPECTED_LABELS:
            for key in PAYLOAD:
                changed = deepcopy(record["execution"]["inputs"])
                changed["bundles"][label][key] = "e" * 64
                with self.subTest(label=label, key=key):
                    self.assertIsNone(readiness.check_reuse(record, changed))

    def test_missing_or_unknown_identity_inputs_refuse_reuse(self):
        record = self.sealed_record()
        current = deepcopy(record["execution"]["inputs"])
        del current["driver"]
        self.assertIsNone(readiness.check_reuse(record, current))
        current = deepcopy(record["execution"]["inputs"])
        current["futureInput"] = "e" * 64
        self.assertIsNone(readiness.check_reuse(record, current))
        record["execution"]["inputs"]["futureInput"] = "e" * 64
        record["execution"]["receiptDigest"] = readiness.receipt_digest(record)
        with self.assertRaisesRegex(ValueError, "missing or unknown inputs"):
            readiness.check_reuse(record, current)

    def test_execution_checksum_binds_the_receipt(self):
        record = self.sealed_record()
        record["genesis"] = "0x" + "e" * 64
        with self.assertRaisesRegex(ValueError, "checksum differs"):
            readiness.check_reuse(record, record["execution"]["inputs"])

    def test_current_inputs_file_has_the_shared_subject_shape(self):
        inputs = self.fresh_inputs()
        output = Path(self.directory.name) / "current-inputs.json"
        with patch.dict(os.environ, {"NOCTIUM_COIN_INPUTS": str(output)}):
            readiness.write_current_inputs(inputs)
        self.assertEqual(json.loads(output.read_bytes()), inputs)
        self.assertEqual(set(json.loads(output.read_bytes())), FIELDS | {"bundles"})

    def invoke_cli(self, mode, record_path, inputs, output):
        arguments = ["coin_readiness.py", mode, "--record", str(record_path), "--work", self.directory.name,
                     "--compiled", str(self.compiled), "--runtime-binary", str(Path(self.directory.name) / "runtime"),
                     "--parameters", self.directory.name, "--compiler", self.record["compilerDigest"]]
        with patch.object(sys, "argv", arguments), patch.object(readiness, "build_inputs", return_value=inputs), \
                patch.dict(os.environ, {"NOCTIUM_COIN_INPUTS": str(output)}), redirect_stdout(io.StringIO()) as captured:
            self.assertEqual(readiness.main(), 0)
            return json.loads(captured.getvalue())

    def test_seal_publishes_current_subject(self):
        record_path = Path(self.directory.name) / "staged-receipt.json"
        record_path.write_text(json.dumps(self.record))
        output = Path(self.directory.name) / "sealed-inputs.json"
        inputs = self.fresh_inputs()
        result = self.invoke_cli("seal", record_path, inputs, output)
        self.assertEqual(result["status"], "sealed")
        self.assertEqual(json.loads(output.read_bytes()), inputs)
        readiness.verify_seal(json.loads(record_path.read_bytes()))

    def test_reuse_publishes_current_subject(self):
        inputs = self.fresh_inputs()
        record_path = Path(self.directory.name) / "sealed-receipt.json"
        record_path.write_text(json.dumps(readiness.seal(self.record, inputs)))
        output = Path(self.directory.name) / "reused-inputs.json"
        result = self.invoke_cli("inspect", record_path, inputs, output)
        self.assertEqual(result["status"], "reused")
        self.assertEqual(json.loads(output.read_bytes()), inputs)


if __name__ == "__main__":
    unittest.main()
