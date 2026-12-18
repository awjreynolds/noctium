"""Offline controls for the Swift runner. Historical rows supply only the receipt shape."""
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
SELECTOR = SWIFT["SELECTOR"]
CASE = SWIFT["CASE"]
MARKER = SWIFT["MARKER"]


def output(raw):
    return f"{CASE} started.\n{MARKER}{raw}\n{CASE} passed (0.420 seconds).\n".encode()


class SwiftK7(unittest.TestCase):
    def setUp(self):
        runs = json.loads((ROOT / "docs/development/swift-localnet-receipts.json").read_bytes())["runs"]
        [row] = [item for item in runs if item["platform"] == "macOS arm64"]
        self.pair = {key: row[key] for key in ("deployment", "call")}
        self.report = dict(self.pair, recoveredTransactionId=row["call"]["transactionId"],
                           callbacks=["cache", "cache", "lookup", "cache", "lookup"],
                           staleReplyRejected=True, sameTransactionBytes=True, privateAcknowledged=True,
                           sourcePrivateValueMatched=True)
        self.raw = json.dumps(self.report)
        self.success = output(self.raw)

    def test_only_one_exact_passing_case_and_one_report(self):
        self.assertEqual(PARSE(b"unrelated private diagnostic\n" + self.success), self.pair)
        for bad in (self.success * 2, self.success.replace(b" passed ", b" skipped "),
                    self.success.replace(b" passed ", b" failed "),
                    self.success.replace(b"TypedPrivateCommit", b"OtherTest"),
                    self.success.replace(MARKER.encode(), b"OTHER "),
                    self.success + (MARKER + self.raw).encode(),
                    output('{"callbacks":[],' + self.raw[1:])):
            with self.assertRaises(ValueError):
                PARSE(bad)

    def test_recovery_and_callback_controls(self):
        for key in ("staleReplyRejected", "sameTransactionBytes", "privateAcknowledged", "sourcePrivateValueMatched"):
            for bad in (False, 1, None, "true"):
                with self.subTest(key=key, bad=bad), self.assertRaises(ValueError):
                    PARSE(output(json.dumps({**self.report, key: bad})))
        for key, bad in (("callbacks", self.report["callbacks"][::-1]), ("callbacks", ["cache"] * 5),
                         ("recoveredTransactionId", self.pair["deployment"]["transactionId"]),
                         ("journal", "private marker")):
            with self.subTest(key=key), self.assertRaises(ValueError):
                PARSE(output(json.dumps({**self.report, key: bad})))

    def test_receipt_fields_and_identity(self):
        for key, bad in (("intentId", self.pair["deployment"]["intentId"]), ("contractStateBytes", 1482.0),
                         ("privateWrite", "secret"), ("transactionId", "0" * 64), ("height", "02"),
                         ("event", "Deploy"), ("contractAddress", "0" * 64)):
            report = deepcopy(self.report)
            report["call"][key] = bad
            with self.subTest(key=key), self.assertRaises(ValueError):
                PARSE(output(json.dumps(report)))

    def test_preflight_stops_before_localnet_and_runner_limits_endpoint(self):
        prepare = SWIFT["prepare"]
        with tempfile.TemporaryDirectory() as directory:
            work = Path(directory)
            (work / "manifest.json").write_bytes(b"manifest")
            (work / "bls_midnight_2p7").write_bytes(b"params")
            files = {"swiftTests": work / "Tests.xctest/Contents/MacOS/Tests"}
            with patch.dict(prepare.__globals__, MANIFEST=hashlib.sha256(b"manifest").hexdigest(),
                            build=lambda _: files), patch.dict(SWIFT["FINALITY"], SRS=hashlib.sha256(b"params").hexdigest()), \
                    patch("subprocess.run", return_value=subprocess.CompletedProcess([], 0, self.success)) as invoke:
                run, binaries = prepare(work, work, work)
                self.assertEqual(binaries, files)
                with self.assertRaises(ValueError):
                    run("https://example.org")
                invoke.assert_not_called()
                self.assertFalse((work / "fixture/localnet.json").exists())
                self.assertEqual(run(SWIFT["FINALITY"]["ENDPOINT"]), self.pair)
                invoke.assert_called_once()
                self.assertEqual(invoke.call_args.args[0], ["xcrun", "xctest", "-XCTest", SELECTOR,
                                                            work / "Tests.xctest"])
                self.assertTrue(invoke.call_args.kwargs["check"])
                self.assertEqual(invoke.call_args.kwargs["stdout"], subprocess.PIPE)
                self.assertEqual(invoke.call_args.kwargs["stderr"], subprocess.STDOUT)
                with self.assertRaises(FileExistsError):
                    run(SWIFT["FINALITY"]["ENDPOINT"])
                invoke.assert_called_once()


if __name__ == "__main__":
    unittest.main()
