"""Offline controls for the Swift runner on synthetic receipts."""
from copy import deepcopy
import hashlib
import json
from pathlib import Path
import runpy
import subprocess
import tempfile
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
SWIFT = runpy.run_path(str(ROOT / "scripts/proofs/native_k7_swift.py"))
PARSE = SWIFT["receipts"]
SYNTHETIC = runpy.run_path(str(ROOT / "tests/synthetic_scalar_runs.py"))
STATE_BYTES = SWIFT["FINALITY"]["STATE_BYTES"]
SELECTOR = SWIFT["SELECTOR"]
CASE = SWIFT["CASE"]
LOSS_SELECTOR = SWIFT["LOSS_SELECTOR"]
LOSS_CASE = SWIFT["LOSS_CASE"]
MARKER = SWIFT["MARKER"]


def output(raw, case=CASE):
    return f"{case} started.\n{MARKER}{raw}\n{case} passed (0.420 seconds).\n".encode()


class SwiftK7(unittest.TestCase):
    def setUp(self):
        self.pair = SYNTHETIC["raw_pair"]("swift")
        self.report = dict(self.pair, recoveredTransactionId=self.pair["call"]["transactionId"],
                           callbacks=["cache", "cache", "lookup", "cache", "lookup"],
                           staleReplyRejected=True, sameTransactionBytes=True, privateAcknowledged=True,
                           sourcePrivateValueMatched=True)
        self.raw = json.dumps(self.report)
        self.success = output(self.raw)
        self.loss = dict(self.report, submittedPhase="Uncertain", restoredPhase="Uncertain", restoredDurable=True,
                         submitReplyDiscarded=True, callSubmitDispatches=1)
        self.loss_pair = dict(self.pair, submitReplyDiscarded=True, callSubmitDispatches=1)
        self.loss_output = output(json.dumps(self.loss), LOSS_CASE)

    def test_lost_reply_requires_its_own_selector_and_durable_uncertainty(self):
        self.assertEqual(PARSE(self.loss_output, lost_submit=True), self.loss_pair)
        for bad in (self.success, output(self.raw, LOSS_CASE), output(json.dumps(self.loss)),
                    self.loss_output + self.success):
            with self.assertRaisesRegex(ValueError, "invalid Swift K7 replay"):
                PARSE(bad, lost_submit=True)
        for bad in (self.loss_output, output(json.dumps(self.loss))):
            with self.assertRaisesRegex(ValueError, "invalid Swift K7 replay"):
                PARSE(bad)
        for field, value in (("submittedPhase", "Submitted"), ("restoredPhase", "Committed"),
                             ("restoredDurable", 1), ("restoredDurable", False), ("restoredDurable", "true"),
                             ("submitReplyDiscarded", 1), ("submitReplyDiscarded", False),
                             ("callSubmitDispatches", 0), ("callSubmitDispatches", 2), ("callSubmitDispatches", True),
                             ("sameTransactionBytes", False), ("privateAcknowledged", False),
                             ("recoveredTransactionId", self.pair["deployment"]["transactionId"]),
                             ("servicePayload", "private-sentinel")):
            with self.subTest(field=field), self.assertRaisesRegex(ValueError, "^invalid Swift K7 replay$"):
                PARSE(output(json.dumps({**self.loss, field: value}), LOSS_CASE), lost_submit=True)

    def test_only_the_loss_build_lists_the_additional_selector(self):
        with tempfile.TemporaryDirectory() as directory:
            work = Path(directory).resolve()
            for suffix in ("package/CNoctium.xcframework/macos-arm64/libnoctium_runtime.a",
                           "build/debug/Tests.xctest/Contents/MacOS/Tests",
                           "package/Tests/NoctiumTests/WitnessSessionTests.swift"):
                path = work / suffix
                path.parent.mkdir(parents=True)
                path.touch()
            for loss in (False, True):
                listing = (SELECTOR + "\n" + (LOSS_SELECTOR + "\n" if loss else "")).encode()
                with patch("sys.platform", "darwin"), patch("platform.machine", return_value="arm64"), \
                        patch("subprocess.run", return_value=subprocess.CompletedProcess([], 0, listing)):
                    files = SWIFT["build"](work, lost_submit=loss)
                    prefix = "swiftLoss" if loss else "swift"
                    self.assertEqual(set(files), {prefix + "Runtime", prefix + "Tests"})
                    self.assertEqual((work / "package/Tests/NoctiumTests/SubmitLossTests.swift").is_file(), loss)
                    with self.assertRaisesRegex(ValueError, "invalid Swift K7 replay"):
                        SWIFT["build"](work, lost_submit=not loss)

    def test_only_one_exact_passing_case_and_one_report(self):
        self.assertEqual(PARSE(b"unrelated private diagnostic\n" + self.success), self.pair)
        for bad, text in (
            (self.success * 2, "invalid Swift K7 replay"),
            (self.success.replace(b" passed ", b" skipped "), "invalid Swift K7 replay"),
            (self.success.replace(b" passed ", b" failed "), "invalid Swift K7 replay"),
            (self.success.replace(b"TypedPrivateCommit", b"OtherTest"), "invalid Swift K7 replay"),
            (
                self.success.replace(MARKER.encode(), b"OTHER "),
                r"not enough values to unpack \(expected 1, got 0\)",
            ),
            (
                self.success + (MARKER + self.raw).encode(),
                r"too many values to unpack \(expected 1(, got 2)?\)",
            ),
            (output('{"callbacks":[],' + self.raw[1:]), "invalid ScalarWitness finality evidence"),
        ):
            with self.assertRaisesRegex(ValueError, text):
                PARSE(bad)

    def test_recovery_and_callback_controls(self):
        for key in ("staleReplyRejected", "sameTransactionBytes", "privateAcknowledged", "sourcePrivateValueMatched"):
            for bad in (False, 1, None, "true"):
                with (
                    self.subTest(key=key, bad=bad),
                    self.assertRaisesRegex(ValueError, "invalid Swift K7 replay"),
                ):
                    PARSE(output(json.dumps({**self.report, key: bad})))
        for key, bad in (("callbacks", self.report["callbacks"][::-1]), ("callbacks", ["cache"] * 5),
                         ("recoveredTransactionId", self.pair["deployment"]["transactionId"]),
                         ("journal", "private marker")):
            with (
                self.subTest(key=key),
                self.assertRaisesRegex(ValueError, "invalid Swift K7 replay"),
            ):
                PARSE(output(json.dumps({**self.report, key: bad})))

    def test_receipt_fields_and_identity(self):
        for key, bad, text in (
            ("intentId", self.pair["deployment"]["intentId"], "invalid Swift K7 replay"),
            ("contractStateBytes", float(STATE_BYTES), "invalid Swift K7 replay"),
            ("contractStateBytes", STATE_BYTES - 1, "invalid Swift K7 replay"),
            ("privateWrite", "secret", "invalid Swift K7 replay"),
            ("transactionId", "0" * 64, "invalid Swift K7 replay"),
            ("height", "02", "invalid ScalarWitness finality evidence"),
            ("event", "Deploy", "invalid ScalarWitness finality evidence"),
            ("contractAddress", "0" * 64, "invalid ScalarWitness finality evidence"),
        ):
            report = deepcopy(self.report)
            report["call"][key] = bad
            with self.subTest(key=key), self.assertRaisesRegex(ValueError, text):
                PARSE(output(json.dumps(report)))

    def test_preflight_stops_before_localnet_and_runner_limits_endpoint(self):
        self.check_runner(False)
        self.check_runner(True)

    def check_runner(self, loss):
        prepare = SWIFT["prepare_lost_submit" if loss else "prepare"]
        selector = LOSS_SELECTOR if loss else SELECTOR
        response = self.loss_output if loss else self.success
        with tempfile.TemporaryDirectory() as directory:
            work = Path(directory)
            (work / "manifest.json").write_bytes(b"manifest")
            (work / "bls_midnight_2p9").write_bytes(b"params")
            files = {"swiftLossTests" if loss else "swiftTests": work / "Tests.xctest/Contents/MacOS/Tests"}

            def build(root, *, lost_submit):
                self.assertEqual(root, work)
                self.assertIs(lost_submit, loss)
                return files

            with patch.dict(prepare.__globals__, MANIFEST=hashlib.sha256(b"manifest").hexdigest(),
                            build=build), patch.dict(SWIFT["FINALITY"], SRS=hashlib.sha256(b"params").hexdigest()), \
                    patch("subprocess.run", return_value=subprocess.CompletedProcess([], 0, response)) as invoke:
                run, binaries = prepare(work, work, work)
                self.assertEqual(binaries, files)
                with self.assertRaisesRegex(ValueError, "invalid Swift K7 replay"):
                    run("https://example.org")
                invoke.assert_not_called()
                self.assertFalse((work / "fixture/localnet.json").exists())
                self.assertEqual(run(SWIFT["FINALITY"]["ENDPOINT"]), self.loss_pair if loss else self.pair)
                invoke.assert_called_once()
                self.assertEqual(invoke.call_args.args[0], ["xcrun", "xctest", "-XCTest", selector,
                                                            work / "Tests.xctest"])
                self.assertTrue(invoke.call_args.kwargs["check"])
                self.assertEqual(invoke.call_args.kwargs["stdout"], subprocess.PIPE)
                self.assertEqual(invoke.call_args.kwargs["stderr"], subprocess.STDOUT)
                with self.assertRaisesRegex(FileExistsError, "/fixture'"):
                    run(SWIFT["FINALITY"]["ENDPOINT"])
                invoke.assert_called_once()


if __name__ == "__main__":
    unittest.main()
