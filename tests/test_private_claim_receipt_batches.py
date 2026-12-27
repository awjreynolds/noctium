"""Check identity comparisons across separately pinned public K9 receipt reports."""

from copy import deepcopy
from hashlib import sha256
import json
from pathlib import Path
import runpy
import subprocess
import sys
from tempfile import TemporaryDirectory
import unittest


ROOT = Path(__file__).resolve().parents[1]
SCRIPT = ROOT / "scripts/proofs/check-private-claim-receipt-batches.py"
sys.path.insert(0, str(SCRIPT.parent))
try:
    CHECKER = runpy.run_path(str(SCRIPT))
finally:
    sys.path.pop(0)
FIXTURE = runpy.run_path(str(ROOT / "tests/test_private_claim_receipt_report.py"))
RECEIPT = CHECKER["RECEIPT"]
MOBILE_AUDITOR = FIXTURE["AUDITOR"]
DESKTOP_AUDITOR = sha256(b"synthetic desktop auditor").hexdigest()
SUFFIX_AUDITOR = FIXTURE["token"]("synthetic common suffix auditor")
MOBILE_BINARIES = FIXTURE["BINARIES"]
DESKTOP_BINARIES = FIXTURE["NATIVE_BINARIES"]


def refusal(reason):
    return f"^{CHECKER['INVALID']}: {reason}$"


class ReceiptBatchesTest(unittest.TestCase):
    def setUp(self):
        fixture = FIXTURE["ReportTest"]()
        fixture.setUp()
        self.mobile = fixture.report
        self.desktop = self.mobile | {
            "auditorSha256": DESKTOP_AUDITOR,
            "hosts": {host: FIXTURE["host_record"](host) for host in ("rust", "cpp")},
        }
        self.compare()

    def recovery_run(self, host, report=None, *, suffix=False, auditor=None):
        mode = f"{host}-recovery"
        if suffix:
            mode += "-suffix"
        if auditor is None:
            auditor = FIXTURE["token"](f"synthetic {mode} auditor")
        binaries = {name: FIXTURE["token"](f"synthetic {mode} {name}")
                    for name in RECEIPT["RECEIPT_BINARIES"][host]}
        if report is None:
            row = FIXTURE["host_record"](mode) | {
                "binaries": binaries, "recovery": dict(RECEIPT["CALL_RECOVERY"]),
            }
            if suffix:
                row["publicStatementSuffix"] = dict(FIXTURE["HANDOFF"].PUBLIC_SUFFIX)
            report = self.mobile | {"auditorSha256": auditor, "hosts": {host: row}}
        raw = json.dumps(report).encode()
        return mode, raw, sha256(raw).hexdigest(), auditor, binaries

    def compare(self, desktop=None, **overrides):
        mobile_raw = json.dumps(self.mobile).encode()
        desktop_raw = json.dumps(self.desktop if desktop is None else desktop).encode()
        pins = {
            "mobile_pin": sha256(mobile_raw).hexdigest(),
            "desktop_pin": sha256(desktop_raw).hexdigest(),
            "mobile_auditor_pin": MOBILE_AUDITOR,
            "desktop_auditor_pin": DESKTOP_AUDITOR,
            "mobile_binary_pins": MOBILE_BINARIES,
            "desktop_binary_pins": DESKTOP_BINARIES,
        }
        return CHECKER["compare"](mobile_raw, desktop_raw, **(pins | overrides))

    def test_preserves_report_pins_and_checks_all_receipts(self):
        result = self.compare()
        self.assertEqual(result["checkedAddresses"], 4)
        self.assertEqual(result["checkedReceipts"], 8)
        for batch, hosts in (("mobile", ["android", "swift"]), ("desktop", ["cpp", "rust"])):
            report = getattr(self, batch)
            self.assertEqual(result[batch], {
                "reportSha256": sha256(json.dumps(report).encode()).hexdigest(),
                "checkedHosts": hosts,
                "checkedReceipts": 4,
            })
        pair = self.desktop["hosts"]["cpp"]["receipts"]
        for row in pair.values():
            event = row["event"]
            self.assertEqual(result["publicStateSha256"][event], row["contractStateSha256"])
            self.assertEqual(result["publicStateBytes"][event], row["contractStateBytes"])

    def test_requires_the_separate_report_and_binary_pins(self):
        for override, reason in zip((
            {"mobile_pin": "1" * 64}, {"desktop_pin": "1" * 64},
            {"mobile_auditor_pin": DESKTOP_AUDITOR}, {"desktop_auditor_pin": MOBILE_AUDITOR},
            {"mobile_binary_pins": MOBILE_BINARIES | {"swiftTests": "1" * 64}},
            {"desktop_binary_pins": DESKTOP_BINARIES | {"rustTests": "1" * 64}},
        ), ("report pin", "report pin", "auditor pin", "auditor pin", "binary pins", "binary pins"), strict=True):
            with (
                self.subTest(override=override),
                self.assertRaisesRegex(
                    ValueError, refusal(reason)
                ),
            ):
                self.compare(**override)
        with self.assertRaisesRegex(
            ValueError, refusal("host set")
        ):
            self.compare(desktop=self.mobile)

    def test_rejects_identity_reuse_between_individually_valid_reports(self):
        mobile_call = self.mobile["hosts"]["android"]["receipts"]["call"]
        for field in ("contractAddress", "transactionId", "intentId", "extrinsicHash"):
            with self.subTest(field=field):
                desktop = deepcopy(self.desktop)
                pair = desktop["hosts"]["cpp"]["receipts"]
                rows = pair.values() if field == "contractAddress" else (pair["deployment"],)
                for row in rows:
                    row[field] = mobile_call[field]
                desktop_raw = json.dumps(desktop).encode()
                reviewed = RECEIPT["review"](
                    desktop_raw, sha256(desktop_raw).hexdigest(), mode="rust-cpp",
                    auditor_pin=DESKTOP_AUDITOR, binary_pins=DESKTOP_BINARIES,
                )
                self.assertEqual(reviewed["checkedReceipts"], 4)
                with self.assertRaisesRegex(ValueError, refusal(f"reused {field}")):
                    self.compare(desktop=desktop)

    def test_rejects_different_state_pins_with_fresh_report_pins(self):
        for field, value in (("contractStateSha256", "1" * 64), ("contractStateBytes", 1)):
            with (
                self.subTest(field=field),
                self.assertRaisesRegex(
                    ValueError, refusal("state digest" if field == "contractStateSha256" else "state size")
                ),
            ):
                desktop = deepcopy(self.desktop)
                desktop["hosts"]["rust"]["receipts"]["call"][field] = value
                self.compare(desktop=desktop)

    def test_keeps_all_recovery_reports_separate_from_normal_runs(self):
        runs = [self.recovery_run(host) for host in ("rust", "cpp", "swift", "android")]
        result = self.compare(recovery_reports=runs)
        self.assertEqual(result["checkedAddresses"], 8)
        self.assertEqual(result["checkedReceipts"], 16)
        self.assertEqual(result["desktop"]["checkedHosts"], ["cpp", "rust"])
        self.assertEqual(result["desktop"]["checkedReceipts"], 4)
        self.assertEqual(result["recoveryReports"].keys(), {row[0] for row in runs})
        for mode, _, pin, _, _ in runs:
            self.assertEqual(result["recoveryReports"][mode], {
                "checkedHosts": [mode.removesuffix("-recovery")], "checkedReceipts": 2,
                "checkedRecovery": RECEIPT["CALL_RECOVERY"], "reportSha256": pin,
            })

    def test_public_suffix_gate_checks_four_hosts_alongside_older_recovery_reports(self):
        runs = [self.recovery_run(host, suffix=True, auditor=SUFFIX_AUDITOR)
                for host in ("rust", "swift", "cpp", "android")]
        runs.append(self.recovery_run("rust"))
        ungated = self.compare(recovery_reports=runs)
        self.assertNotIn("checkedPublicStatementSuffixHosts", ungated)
        self.assertNotIn("publicStatementSuffix", ungated)

        result = self.compare(recovery_reports=runs, require_all_public_suffixes=True)
        self.assertEqual(result["checkedPublicStatementSuffixHosts"], ["android", "cpp", "rust", "swift"])
        self.assertEqual(result["publicStatementSuffix"], FIXTURE["HANDOFF"].PUBLIC_SUFFIX)
        self.assertEqual(result["recoveryReports"].keys(), {run[0] for run in runs})
        self.assertEqual(result["checkedAddresses"], 9)
        self.assertEqual(result["checkedReceipts"], 18)

    def test_public_suffix_gate_rejects_missing_host_or_different_auditor(self):
        partial = [self.recovery_run(host, suffix=True, auditor=SUFFIX_AUDITOR)
                   for host in ("rust", "cpp", "swift")]
        for additional in (
            [],
            [self.recovery_run("android")],
            [self.recovery_run("android", suffix=True, auditor=DESKTOP_AUDITOR)],
        ):
            with self.subTest(modes=[run[0] for run in additional]):
                runs = partial + additional
                self.assertEqual(self.compare(recovery_reports=runs)["checkedReceipts"], 8 + 2 * len(runs))
                with self.assertRaisesRegex(ValueError, refusal("suffix auditor" if additional and additional[0][0].endswith("-suffix") else "suffix hosts")):
                    self.compare(recovery_reports=runs, require_all_public_suffixes=True)

    def normal_cli_args(self, directory):
        args = [sys.executable, "-B", str(SCRIPT)]
        for batch, report, auditor, pins in (
            ("mobile", self.mobile, MOBILE_AUDITOR, MOBILE_BINARIES),
            ("desktop", self.desktop, DESKTOP_AUDITOR, DESKTOP_BINARIES),
        ):
            raw = json.dumps(report).encode()
            path = directory / f"{batch}.json"
            path.write_bytes(raw)
            args.extend((f"--{batch}-receipts", str(path), f"--{batch}-receipts-sha256",
                         sha256(raw).hexdigest(), f"--{batch}-auditor-sha256", auditor))
            for name, pin in pins.items():
                args.extend((f"--{batch}-binary-sha256", f"{name}={pin}"))
        return args

    def test_cli_keeps_binary_pins_in_their_recovery_group(self):
        with TemporaryDirectory() as temporary:
            directory = Path(temporary)
            args = self.normal_cli_args(directory)
            groups = {}
            for host in ("cpp", "swift"):
                mode, raw, pin, auditor, binaries = self.recovery_run(host)
                path = directory / f"{mode}.json"
                path.write_bytes(raw)
                groups[host] = (["--recovery-report", mode, str(path), pin, auditor],
                                [f"{name}={digest}" for name, digest in binaries.items()])
            cpp_group, cpp_pins = groups["cpp"]
            swift_group, swift_pins = groups["swift"]
            command = [*args, *swift_group, *swift_pins, *cpp_group]
            process = subprocess.run([*command, *cpp_pins], capture_output=True, check=True)

            first_role, _, first_pin = cpp_pins[0].partition("=")
            second_role, _, second_pin = cpp_pins[1].partition("=")
            for label, bad_pins in (
                ("duplicate role", [*cpp_pins, cpp_pins[0]]),
                ("crossed roles", [f"{first_role}={second_pin}", f"{second_role}={first_pin}"]),
            ):
                with self.subTest(label=label):
                    rejected = subprocess.run([*command, *bad_pins], capture_output=True, check=False)
                    self.assertEqual(rejected.returncode, 1)
                    self.assertEqual(rejected.stdout, b"")
                    self.assertEqual(rejected.stderr, (CHECKER["INVALID"] + "\n").encode())
        result = json.loads(process.stdout)
        self.assertEqual(result["recoveryReports"].keys(), {"cpp-recovery", "swift-recovery"})
        self.assertEqual(result["checkedReceipts"], 12)

    def test_cli_public_suffix_gate_requires_all_four_verified_hosts(self):
        with TemporaryDirectory() as temporary:
            directory = Path(temporary)
            partial = self.normal_cli_args(directory)
            groups = {}
            for host in ("rust", "swift", "cpp", "android"):
                mode, raw, pin, auditor, binaries = self.recovery_run(host, suffix=True, auditor=SUFFIX_AUDITOR)
                path = directory / f"{mode}.json"
                path.write_bytes(raw)
                groups[host] = ["--recovery-report", mode, str(path), pin, auditor,
                                *(f"{name}={digest}" for name, digest in binaries.items())]
            for host in ("rust", "swift", "cpp"):
                partial.extend(groups[host])

            ungated = subprocess.run(partial, capture_output=True, check=True)
            self.assertEqual(json.loads(ungated.stdout)["recoveryReports"].keys(),
                             {"rust-recovery-suffix", "swift-recovery-suffix", "cpp-recovery-suffix"})

            gate = "--require-all-public-suffixes"
            rejected = subprocess.run([*partial, gate], capture_output=True, check=False)
            self.assertEqual(rejected.returncode, 1)
            self.assertEqual(rejected.stdout, b"")
            self.assertEqual(rejected.stderr, (CHECKER["INVALID"] + "\n").encode())

            accepted = subprocess.run([*partial, *groups["android"], gate], capture_output=True, check=True)
            complete = json.loads(accepted.stdout)
            self.assertEqual(complete["checkedPublicStatementSuffixHosts"], ["android", "cpp", "rust", "swift"])
            self.assertEqual(complete["publicStatementSuffix"], FIXTURE["HANDOFF"].PUBLIC_SUFFIX)
            self.assertEqual(complete["checkedReceipts"], 16)

    def test_requires_a_distinct_mode_and_complete_pins_for_each_recovery_report(self):
        rust = self.recovery_run("rust")
        cpp = self.recovery_run("cpp")
        mode, raw, pin, auditor, binaries = rust
        self.assertEqual(self.compare(recovery_reports=(rust, cpp))["checkedReceipts"], 12)
        for runs, reason in zip((
            (("rust", raw, pin, auditor, binaries),),
            ((mode, raw, cpp[2], auditor, binaries), cpp),
            ((mode, raw, pin, cpp[3], binaries), cpp),
            ((mode, raw, pin, auditor, cpp[4]), cpp),
            ((mode, raw, pin, auditor, {"rustTests": DESKTOP_BINARIES["rustTests"]}), cpp),
            ((mode, raw, pin, auditor, {}),),
        ), ("recovery mode", "report pin", "auditor pin", "binary roles", "binary pins", "binary roles"), strict=True):
            with self.subTest(modes=[row[0] for row in runs]), self.assertRaisesRegex(ValueError, refusal(reason)):
                self.compare(recovery_reports=runs)

    def test_rejects_two_individually_valid_reports_for_the_same_recovery_mode(self):
        first = self.recovery_run("rust")
        second_report = json.loads(first[1])
        second_report["hosts"]["rust"]["receipts"] = FIXTURE["host_record"]("rust recovery repeat")["receipts"]
        second = self.recovery_run("rust", second_report)
        self.assertNotEqual(first[2], second[2])
        for run in (first, second):
            self.assertEqual(self.compare(recovery_reports=(run,))["checkedReceipts"], 10)
        with self.assertRaisesRegex(ValueError, refusal("duplicate recovery mode")):
            self.compare(recovery_reports=(first, second))

    def test_refuses_recovery_identity_reuse_across_reports(self):
        rust = self.recovery_run("rust")
        rust_report = json.loads(rust[1])
        sources = [
            (row, ()) for batch in (self.desktop, self.mobile) for row in batch["hosts"].values()
        ] + [(rust_report["hosts"]["rust"], (rust,))]
        for source, other_recovery in sources:
            for field in ("contractAddress", "transactionId", "intentId", "extrinsicHash"):
                with self.subTest(source=source["binaries"].keys(), field=field):
                    report = json.loads(self.recovery_run("cpp")[1])
                    pair = report["hosts"]["cpp"]["receipts"]
                    rows = pair.values() if field == "contractAddress" else (pair["deployment"],)
                    for row in rows:
                        row[field] = source["receipts"]["call"][field]
                    changed = self.recovery_run("cpp", report)
                    mode, raw, pin, auditor, binaries = changed
                    individual = RECEIPT["review"](raw, pin, mode=mode, auditor_pin=auditor, binary_pins=binaries)
                    self.assertEqual(individual["checkedReceipts"], 2)
                    with self.assertRaisesRegex(ValueError, refusal(f"reused {field}")):
                        self.compare(recovery_reports=(*other_recovery, changed))


if __name__ == "__main__":
    unittest.main()
