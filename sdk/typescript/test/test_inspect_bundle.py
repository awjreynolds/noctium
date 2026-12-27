"""Check the installed inspection bundle without opening a browser or ledger."""
from pathlib import Path
import unittest
from unittest.mock import patch

import replay_browser_inspect as runner
import replay_versions as versions


class InspectionBundle(unittest.TestCase):
    def test_non_browser_probes(self):
        def probe(tool, command, pattern):
            self.assertNotEqual(tool, "chrome")
            if tool == "node":
                return ("24.14.1", "darwin", "arm64")
            return ("1.0.0",)

        with patch.object(versions, "_probe", side_effect=probe):
            self.assertNotIn("chrome", versions.capture_non_browser_versions())

    def test_each_host_probes_its_own_tools(self):
        for chrome, probe in ((False, "capture_non_browser_versions"), (True, "capture_versions")):
            with self.subTest(chrome=chrome), \
                    patch.object(runner.build, "inputs", return_value=(b"op", {"archive": "a"}, {})) as inputs, \
                    patch.dict(runner.os.environ, CARGO_TARGET_DIR="target"):
                self.assertEqual(runner.inputs(Path("prepared"), chrome), {"archive": "a"})
                [used] = inputs.call_args.kwargs.values()
                self.assertEqual(used.__name__, probe)

    def test_a_report_names_its_archive_host_and_drivers(self):
        for chrome in (False, True):
            expected = runner.identity("a" * 64, chrome)
            self.assertEqual(runner.BRIDGE in expected["driverSha256"], chrome)
            for client in (*({**expected, key: "other"} for key in expected), runner.identity("a" * 64, not chrome)):
                with self.subTest(client=client), self.assertRaisesRegex(ValueError, "browser identity"):
                    runner.validate({"client": client, "finality": {}}, expected)
            with self.assertRaisesRegex(ValueError, "browser receipts"):
                runner.validate({"client": expected, "finality": {}}, expected)

    def test_transcript_and_fields(self):
        expected = runner.identity("a" * 64, False)
        entry = {"seedValue": "0", "receipt": {}, "call": {}, "transcriptSha256": "b" * 64}

        def validate(row, digest="b" * 64):
            with patch.dict(runner.INIT, validate_finality=lambda data, inspect: ["row"],
                            transcript_digest=lambda _: digest):
                return runner.validate({"client": expected, "finality": {"deployments": [row]}}, expected)

        self.assertEqual(validate(entry), ["row"])
        with self.assertRaisesRegex(ValueError, "browser transcript"):
            validate(entry, "c" * 64)
        with self.assertRaisesRegex(ValueError, "browser inspection fields"):
            validate({**entry, "attemptId": "private"})


if __name__ == "__main__":
    unittest.main()
