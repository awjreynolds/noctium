#!/usr/bin/env python3
"""Read-only fake adb checks for the Android smoke emulator preflight."""

import json
import os
from pathlib import Path
import subprocess
import tempfile
import unittest


SCRIPT = Path(__file__).with_name("check-smoke-emulator.sh")
SERIAL = "emulator-5554"
QUERIES = [
    ["get-state"],
    ["shell", "getprop", "ro.kernel.qemu"],
    ["shell", "getprop", "sys.boot_completed"],
    ["shell", "getprop", "ro.build.version.sdk"],
    ["shell", "getprop", "ro.product.cpu.abi"],
]
FAKE_ADB = """#!/usr/bin/env python3
import json
import os
from pathlib import Path
import sys

args = sys.argv[1:]
with Path(os.environ['FAKE_ADB_LOG']).open('a') as log:
    log.write(json.dumps(args) + '\\n')
if args[:2] != ['-s', os.environ['FAKE_ADB_SERIAL']]:
    sys.exit(90)
query = args[2:]
scenario = json.loads(os.environ['FAKE_ADB_SCENARIO'])
if query == ['get-state']:
    print(scenario['state'])
elif query == ['shell', 'getprop', 'ro.kernel.qemu']:
    print(scenario['emulator'])
elif query == ['shell', 'getprop', 'sys.boot_completed']:
    print(scenario['boot'])
elif query == ['shell', 'getprop', 'ro.build.version.sdk']:
    print(scenario['api'])
elif query == ['shell', 'getprop', 'ro.product.cpu.abi']:
    print(scenario['abi'])
elif query == ['shell', 'getprop', 'ro.build.fingerprint']:
    print(scenario['fingerprint'])
else:
    sys.exit(91)
"""


class SmokeEmulatorPreflightTests(unittest.TestCase):
    def run_preflight(self, changes=None, serial=SERIAL):
        scenario = {
            "state": "device",
            "emulator": "1",
            "boot": "1",
            "api": "35",
            "abi": "arm64-v8a",
        }
        scenario.update(changes or {})
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            adb = root / "adb"
            adb.write_text(FAKE_ADB)
            adb.chmod(0o755)
            log = root / "adb-calls.jsonl"
            env = os.environ.copy()
            env.update(
                ADB=str(adb),
                FAKE_ADB_LOG=str(log),
                FAKE_ADB_SERIAL=SERIAL,
                FAKE_ADB_SCENARIO=json.dumps(scenario),
            )
            command = ["bash", str(SCRIPT)]
            if serial is not None:
                command.append(serial)
            result = subprocess.run(command, text=True, capture_output=True, env=env)
            calls = [json.loads(line) for line in log.read_text().splitlines()] if log.exists() else []
        return result, calls

    def assert_read_only_selected_queries(self, calls):
        for call in calls:
            self.assertEqual(call[:2], ["-s", SERIAL])
            self.assertIn(call[2:], QUERIES)
        self.assertEqual(calls, [["-s", SERIAL, *query] for query in QUERIES[: len(calls)]])

    def test_booted_api_35_arm64_emulator(self):
        result, calls = self.run_preflight()
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(result.stdout, f"serial={SERIAL} api=35 abi=arm64-v8a\n")
        self.assert_read_only_selected_queries(calls)
        self.assertEqual(len(calls), len(QUERIES))

    def test_rejects_wrong_device_states_without_writes(self):
        cases = [
            ({"emulator": "0"}, "not an emulator", 2),
            ({"state": "offline"}, "offline", 1),
            ({"state": "unauthorized"}, "unauthorized", 1),
            ({"boot": "0"}, "not completed boot", 3),
            ({"api": "36"}, "expected 35", 4),
            ({"abi": "x86_64"}, "expected arm64-v8a", 5),
        ]
        for scenario, expected_error, expected_calls in cases:
            with self.subTest(scenario=scenario):
                result, calls = self.run_preflight(scenario)
                self.assertEqual(result.returncode, 1)
                self.assertEqual(result.stdout, "")
                self.assertIn(expected_error, result.stderr)
                self.assert_read_only_selected_queries(calls)
                self.assertEqual(len(calls), expected_calls)

    def test_requires_an_explicit_serial_without_querying_adb(self):
        result, calls = self.run_preflight(serial=None)
        self.assertEqual(result.returncode, 2)
        self.assertIn("EMULATOR_SERIAL", result.stderr)
        self.assertEqual(calls, [])


if __name__ == "__main__":
    unittest.main()
