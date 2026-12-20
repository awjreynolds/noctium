"""Test the offline named SDK readback directory checker."""
import hashlib
import json
from pathlib import Path
import runpy
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
SCRIPT = ROOT / "scripts/proofs/check-named-sdk-readbacks.py"
SUMMARIZE = runpy.run_path(str(SCRIPT))["summarize"]
BINDING = "node_modules/@noctium/sdk/dist/binding.js"
CURRENT_BINDING = "c9a53bdebb62e41b14781030a825fcd793a3309633ff7abb07bbc28f3c49f0a0"
COUNTS = {"sdk-caller-readback.json": 131072, "sdk-constructor-readback.json": 65536,
          "sdk-inspect-readback.json": 65536, "sdk-pair-arguments-readback.json": 131072,
          "sdk-pair-witness-readback.json": 131072, "sdk-scalar-readback.json": 65536}
CONSTRUCTOR = "sdk-constructor-readback.json"
INSPECT = "sdk-inspect-readback.json"


class MeasuredReadbacks(unittest.TestCase):
    def test_retained_summary_matches_all_six_measured_reports(self):
        directory = ROOT / "docs/development/sdk-named-readbacks-2026-12-20"
        actual = SUMMARIZE(directory)
        self.assertEqual(actual["totalCount"], 589824)
        self.assertIs(actual["releaseCredit"], False)
        self.assertEqual({k: v["count"] for k, v in actual["readbacks"].items()}, COUNTS)
        self.assertEqual((directory / "summary.json").read_bytes(),
                         (json.dumps(actual, indent=2, sort_keys=True) + "\n").encode())


class NamedSDKReadbacks(unittest.TestCase):
    def setUp(self):
        temporary = tempfile.TemporaryDirectory()
        self.addCleanup(temporary.cleanup)
        self.directory = Path(temporary.name)
        self.originals = {name: (ROOT / "docs/development" / name).read_bytes() for name in COUNTS}
        for name, raw in self.originals.items():
            report = json.loads(raw)
            report["clientSha256"][BINDING] = CURRENT_BINDING
            if name == INSPECT:
                report["constructorReadbackSha256"] = hashlib.sha256(
                    (self.directory / CONSTRUCTOR).read_bytes()).hexdigest()
            (self.directory / name).write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")

    def invoke(self):
        return subprocess.run([sys.executable, SCRIPT, self.directory], cwd=self.directory,
                              capture_output=True, text=True)

    def test_cli_summarizes_verified_files_without_an_archive(self):
        (self.directory / "other-evidence.json").write_text("{}")
        before = {path.name: path.read_bytes() for path in self.directory.iterdir()}
        result = self.invoke()
        self.assertEqual(result.returncode, 0, result.stderr)
        expected = {name: {"operation": json.loads(before[name])["operation"], "count": count,
                           "sha256": hashlib.sha256(before[name]).hexdigest()}
                    for name, count in COUNTS.items()}
        self.assertEqual(json.loads(result.stdout), {"schemaVersion": 1, "releaseCredit": False,
                                                     "readbacks": expected, "totalCount": 589824})
        self.assertEqual({path.name: path.read_bytes() for path in self.directory.iterdir()}, before)

    def test_rejects_incomplete_and_extra_readback_inventories(self):
        extra = self.directory / "sdk-unexpected-readback.json"
        for name in COUNTS:
            with self.subTest(name=name):
                path = self.directory / name
                raw = path.read_bytes()
                path.unlink()
                with self.assertRaisesRegex(ValueError, f"missing {name}"):
                    SUMMARIZE(self.directory)
                path.write_bytes(raw)
        extra.write_bytes(raw)
        with self.assertRaisesRegex(ValueError, f"unexpected {extra.name}"):
            SUMMARIZE(self.directory)

    def test_rejects_each_predecessor_in_a_current_set(self):
        for name, original in self.originals.items():
            with self.subTest(name=name):
                path = self.directory / name
                current = path.read_bytes()
                path.write_bytes(original)
                with self.assertRaisesRegex(ValueError, f"unexpected named SDK readback: .*{name}"):
                    SUMMARIZE(self.directory)
                path.write_bytes(current)

    def test_cli_rejects_predecessor_set_without_emitting_summary(self):
        for name, raw in self.originals.items():
            (self.directory / name).write_bytes(raw)
        result = self.invoke()
        self.assertEqual(result.returncode, 1)
        self.assertIn("unexpected named SDK readback", result.stderr)
        self.assertEqual(result.stdout, "")

    def test_rejects_a_report_changed_after_live_validation(self):
        coverage = SUMMARIZE.__globals__["COVERAGE"]
        check_readbacks = coverage["check_readbacks"]
        path = self.directory / CONSTRUCTOR

        def replace_report(directory, *, live):
            self.assertIs(live, True)
            check_readbacks(directory, live=live)
            report = json.loads(path.read_bytes())
            report["count"] = 1
            path.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")

        with patch.dict(coverage, check_readbacks=replace_report):
            with self.assertRaisesRegex(ValueError, "SDK readback changed during verification"):
                SUMMARIZE(self.directory)


if __name__ == "__main__":
    unittest.main()
