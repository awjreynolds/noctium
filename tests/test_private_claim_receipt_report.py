"""Exercise the offline reader with fabricated receipts and digest arguments."""

from copy import deepcopy
from hashlib import sha256
import json
from pathlib import Path
import runpy
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch


ROOT = Path(__file__).resolve().parents[1]
SCRIPT = ROOT / "scripts/proofs/check-private-claim-receipt-report.py"
sys.path.insert(0, str(SCRIPT.parent))
try:
    READER = runpy.run_path(str(SCRIPT))
finally:
    sys.path.pop(0)
HANDOFF = READER["handoff"]
AUDITOR = sha256(b"synthetic auditor").hexdigest()
BINARIES = {name: sha256(("synthetic " + name).encode()).hexdigest()
            for name in ("swiftRuntime", "swiftTests", "androidAar", "androidApk")}
NATIVE_BINARIES = {name: sha256(("synthetic " + name).encode()).hexdigest()
                   for name in ("rustTests", "cppRuntime", "cppTests")}


def token(text):
    return sha256(text.encode()).hexdigest()


def host_record(host):
    address = token(host + " synthetic address")
    pair = {}
    for key, event, height in (("deployment", "Deploy", 2), ("call", "Call", 8)):
        label = host + " synthetic " + event
        state_size, state_digest = HANDOFF.STATE[event]
        pair[key] = dict(event=event, height=str(height), finalizedHeight=str(height + 1),
                         blockHash=token(label + " block"), finalizedHash=token(label + " finalized"),
                         contractAddress=address, transactionId=token(label + " transaction"),
                         extrinsicHash=token(label + " extrinsic"), extrinsicIndex=4,
                         intentId=token(label + " intent"), contractStateBytes=state_size,
                         contractStateSha256=state_digest)
    return dict(start=dict(height="0", blockHash=HANDOFF.K7["GENESIS"]), receipts=pair,
                binaries={name: pin for name, pin in (BINARIES | NATIVE_BINARIES).items()
                          if name.startswith(host)})


class CompilerDigestTest(unittest.TestCase):
    def test_the_report_names_the_compiler_of_the_reviewed_specification(self):
        reference = HANDOFF.reviewed_record()
        policy = reference["specification"]["policy"] | {"genesis": HANDOFF.K7["GENESIS"]}
        reference["specification"] |= {"policy": policy, "compilerDigest": token("compiler")}
        self.enterContext(patch.object(HANDOFF, "reviewed_record", return_value=reference))
        fixture = ReportTest()
        fixture.setUp()
        for value in (token("another compiler"), token("compiler").upper(), None):
            fixture.report["compilerDigest"] = value
            with self.subTest(value=value), self.assertRaisesRegex(ValueError, READER["INVALID"]):
                fixture.review()
        del fixture.report["compilerDigest"]
        with self.assertRaisesRegex(ValueError, READER["INVALID"]):
            fixture.review()


class ReportTest(unittest.TestCase):
    def setUp(self):
        reference = HANDOFF.reviewed_record()
        self.report = dict(mode="disposableDevelopmentReplay", operation="PrivateClaim.claim", k=9,
                           manifestSha256=reference["material"]["manifestSha256"],
                           compilerDigest=reference["specification"]["compilerDigest"],
                           auditorSha256=AUDITOR,
                           hosts={host: host_record(host) for host in ("swift", "android")})
        self.review()

    def review(self, raw=None, **replacements):
        raw = json.dumps(self.report).encode() if raw is None else raw
        args = dict(pin=sha256(raw).hexdigest(), mode="both", auditor_pin=AUDITOR, binary_pins=BINARIES)
        args.update(replacements)
        return READER["review"](raw, **args)

    def test_explicit_host_modes(self):
        self.assertEqual(self.review()["checkedReceipts"], 4)
        for host in ("swift", "android"):
            with self.subTest(host=host):
                result = self.report | {"hosts": {host: self.report["hosts"][host]}}
                pins = result["hosts"][host]["binaries"]
                raw = json.dumps(result).encode()
                self.assertEqual(self.review(raw, mode=host, binary_pins=pins)["checkedHosts"], [host])
                with self.assertRaisesRegex(ValueError, READER["INVALID"]):
                    self.review(raw)

    def test_recovery_requires_its_own_rust_report_and_exact_dispatch_count(self):
        host = host_record("rust")
        report = self.report | {"hosts": {"rust": host}}
        def check(mode):
            return self.review(json.dumps(report).encode(), mode=mode, binary_pins=host["binaries"])

        with self.assertRaisesRegex(
            ValueError, "invalid retained PrivateClaim K9 SDK receipt report"
        ):
            check("rust-recovery")
        host["recovery"] = {"boundary": "lostSubmitAcknowledgement", "callSubmitDispatches": 1,
                            "recoveredSameTransaction": True, "seedless": True}
        self.assertEqual(check("rust-recovery")["checkedRecovery"], host["recovery"])
        with self.assertRaisesRegex(ValueError, READER["INVALID"]):
            check("rust")
        for count in (2, True, 1.0, "1"):
            host["recovery"]["callSubmitDispatches"] = count
            with self.subTest(count=count), self.assertRaisesRegex(ValueError, READER["INVALID"]):
                check("rust-recovery")

    def test_additional_recovery_modes_require_their_own_singleton_report(self):
        for host in ("cpp", "swift", "android"):
            with self.subTest(host=host):
                row = host_record(host)
                pins = row["binaries"]
                report = self.report | {"hosts": {host: row}}
                mode = f"{host}-recovery"

                def check(selected_mode):
                    return self.review(json.dumps(report).encode(), mode=selected_mode, binary_pins=pins)

                with self.assertRaisesRegex(
                    ValueError, "invalid retained PrivateClaim K9 SDK receipt report"
                ):
                    check(mode)
                row["recovery"] = dict(READER["CALL_RECOVERY"])
                result = check(mode)
                self.assertEqual(result["checkedHosts"], [host])
                self.assertEqual(result["checkedRecovery"], row["recovery"])
                for wrong_mode in (host, "all", "rust-recovery"):
                    with (
                        self.subTest(mode=wrong_mode),
                        self.assertRaisesRegex(ValueError, READER["INVALID"]),
                    ):
                        check(wrong_mode)
                row["recovery"]["seedless"] = 1
                with self.assertRaisesRegex(ValueError, READER["INVALID"]):
                    check(mode)

    def test_suffix_modes_require_and_return_the_audited_suffix_for_each_host(self):
        for host in ("rust", "cpp", "swift", "android"):
            with self.subTest(host=host):
                row = host_record(host) | {"recovery": dict(READER["CALL_RECOVERY"])}
                report = self.report | {"hosts": {host: row}}
                legacy_mode = f"{host}-recovery"
                suffix_mode = f"{legacy_mode}-suffix"

                def check(mode):
                    return self.review(json.dumps(report).encode(), mode=mode, binary_pins=row["binaries"])

                self.assertNotIn("publicStatementSuffix", check(legacy_mode))
                with self.assertRaisesRegex(ValueError, READER["INVALID"]):
                    check(suffix_mode)

                row["publicStatementSuffix"] = dict(HANDOFF.PUBLIC_SUFFIX)
                result = check(suffix_mode)
                self.assertEqual(result["checkedHosts"], [host])
                self.assertEqual(result["checkedReceipts"], 2)
                self.assertEqual(result["checkedRecovery"], READER["CALL_RECOVERY"])
                self.assertEqual(result["publicStatementSuffix"], HANDOFF.PUBLIC_SUFFIX)

                for downgraded_mode in (legacy_mode, host):
                    with self.subTest(mode=downgraded_mode), self.assertRaisesRegex(ValueError, READER["INVALID"]):
                        check(downgraded_mode)
                del row["recovery"]
                with self.assertRaisesRegex(ValueError, READER["INVALID"]):
                    check(suffix_mode)

    def test_suffix_mode_rejects_changed_evidence_even_with_a_fresh_report_pin(self):
        row = host_record("rust") | {"recovery": dict(READER["CALL_RECOVERY"])}
        report = self.report | {"hosts": {"rust": row}}
        suffix = HANDOFF.PUBLIC_SUFFIX

        def check(value):
            row["publicStatementSuffix"] = value
            return self.review(json.dumps(report).encode(), mode="rust-recovery-suffix",
                               binary_pins=row["binaries"])

        self.assertEqual(check(suffix)["publicStatementSuffix"], suffix)
        for label, changed in (
            ("wrong arity", suffix | {"arity": suffix["arity"] - 1}),
            ("floating arity", suffix | {"arity": float(suffix["arity"])}),
            ("string arity", suffix | {"arity": str(suffix["arity"])}),
            ("wrong digest", suffix | {"sha256": token("unrelated statement suffix")}),
            ("non-string digest", suffix | {"sha256": True}),
            ("extra raw values", suffix | {"values": ["1", "2"]}),
            ("wrong container", [suffix]),
        ):
            with self.subTest(label=label), self.assertRaisesRegex(ValueError, READER["INVALID"]):
                check(changed)

    def test_native_and_four_host_modes(self):
        for mode, hosts in (
            ("rust", ("rust",)), ("cpp", ("cpp",)), ("rust-cpp", ("rust", "cpp")),
            ("all", ("swift", "android", "rust", "cpp")),
        ):
            with self.subTest(mode=mode):
                report = self.report | {"hosts": {host: host_record(host) for host in hosts}}
                raw = json.dumps(report).encode()
                pins = {name: pin for host in report["hosts"].values() for name, pin in host["binaries"].items()}
                result = self.review(raw, mode=mode, binary_pins=pins)
                self.assertEqual(result["checkedHosts"], sorted(hosts))
                self.assertEqual(result["checkedReceipts"], 2 * len(hosts))
                with self.assertRaisesRegex(ValueError, READER["INVALID"]):
                    self.review(raw, binary_pins=pins)

    def test_four_host_report_rejects_crossed_receipts_and_binary_roles(self):
        self.report["hosts"].update({host: host_record(host) for host in ("rust", "cpp")})
        pins = BINARIES | NATIVE_BINARIES
        self.assertEqual(self.review(mode="all", binary_pins=pins)["checkedReceipts"], 8)
        with self.assertRaisesRegex(
            ValueError, "invalid retained PrivateClaim K9 SDK receipt report"
        ):
            self.review(mode="all", binary_pins=BINARIES)

        changed = deepcopy(self.report)
        changed["hosts"]["rust"]["binaries"]["rustRuntime"] = token("unrelated proof runtime")
        with self.assertRaisesRegex(
            ValueError, "invalid retained PrivateClaim K9 SDK receipt report"
        ):
            self.review(json.dumps(changed).encode(), mode="all", binary_pins=pins)

        changed = deepcopy(self.report)
        changed["hosts"]["cpp"]["binaries"]["cppRuntime"] = pins["cppTests"]
        with self.assertRaisesRegex(
            ValueError, "invalid retained PrivateClaim K9 SDK receipt report"
        ):
            self.review(json.dumps(changed).encode(), mode="all", binary_pins=pins)

        changed = deepcopy(self.report)
        changed["hosts"]["rust"]["receipts"]["deployment"]["transactionId"] = (
            self.report["hosts"]["android"]["receipts"]["call"]["transactionId"])
        with self.assertRaisesRegex(
            ValueError, "invalid retained PrivateClaim K9 SDK receipt report"
        ):
            self.review(json.dumps(changed).encode(), mode="all", binary_pins=pins)

    def test_arg_pins_are_mandatory_and_exact(self):
        for changes in (
            dict(pin="1" * 64),
            dict(auditor_pin="1" * 64),
            dict(binary_pins={}),
            dict(binary_pins=BINARIES | {"swiftTests": "1" * 64}),
            dict(binary_pins=BINARIES | {"cppTests": "1" * 64}),
            dict(mode="android"),
            dict(mode="either"),
        ):
            with (
                self.subTest(changes=changes),
                self.assertRaisesRegex(
                    ValueError, "invalid retained PrivateClaim K9 SDK receipt report"
                ),
            ):
                self.review(**changes)

    def test_rejects_invalid_json_and_raw_bytes(self):
        raw = json.dumps(self.report).encode()
        for content in (b"\xff", raw + b"junk", b" " * 16385, b'{"k": 9, ' + raw[1:],
                        raw.replace(b'"height": "8"', b'"height": "8", "height": "8"', 1)):
            with (
                self.subTest(size=len(content)),
                self.assertRaisesRegex(
                    ValueError, "invalid retained PrivateClaim K9 SDK receipt report"
                ),
            ):
                self.review(content)

    def test_rejects_mutations_even_with_matching_report_pin(self):
        swift = ("hosts", "swift")
        android = ("hosts", "android")
        call = swift + ("receipts", "call")
        deploy = swift + ("receipts", "deployment")
        deployment = self.report["hosts"]["swift"]["receipts"]["deployment"]
        android_call = self.report["hosts"]["android"]["receipts"]["call"]
        changes = (
            (("mode",), "offlinePreflight"),
            (("k",), 9.0),
            (("operation",), "Other.claim"),
            (("manifestSha256",), "1" * 64),
            (("trace",), "extra"),
            (swift + ("rawOutput",), "extra"),
            (swift + ("start", "extra"), {}),
            (swift + ("start", "blockHash"), "1" * 64),
            (swift + ("start", "blockHash"), "1" * 63),
            (swift + ("start", "height"), "2"),
            (swift + ("binaries", "swiftExtra"), "1" * 64),
            (swift + ("binaries", "swiftTests"), "1" * 64),
            (call + ("privateWitness",), "extra"),
            (call + ("contractAddress",), "1" * 64),
            (call + ("contractStateSha256",), "1" * 64),
            (call + ("contractStateBytes",), 1874.0),
            (call + ("height",), "08"),
            (call + ("finalizedHeight",), "7"),
            (call + ("finalizedHash",), deployment["blockHash"]),
            (call + ("extrinsicIndex",), True),
            (call + ("transactionId",), android_call["transactionId"]),
            (call + ("intentId",), android_call["intentId"]),
            (call + ("extrinsicHash",), android_call["extrinsicHash"]),
        )
        for path, new in changes:
            with self.subTest(path=path):
                report = deepcopy(self.report)
                item = report
                for part in path[:-1]:
                    item = item[part]
                item[path[-1]] = new
                with self.assertRaisesRegex(
                    ValueError, "invalid retained PrivateClaim K9 SDK receipt report"
                ):
                    self.review(json.dumps(report).encode())
        report = deepcopy(self.report)
        for key in (call, deploy):
            row = report
            for part in key:
                row = row[part]
            row["contractAddress"] = android_call["contractAddress"]
        with self.assertRaisesRegex(
            ValueError, "invalid retained PrivateClaim K9 SDK receipt report"
        ):
            self.review(json.dumps(report).encode())
        report = deepcopy(self.report)
        del report["hosts"]["android"]["receipts"]["call"]
        with self.assertRaisesRegex(
            ValueError, "invalid retained PrivateClaim K9 SDK receipt report"
        ):
            self.review(json.dumps(report).encode())

    def test_cli_requires_unique_binary_options(self):
        experiments = ROOT / "build/experiments"
        experiments.mkdir(parents=True, exist_ok=True)
        with tempfile.TemporaryDirectory(prefix="synthetic-k9-report.", dir=experiments) as directory:
            report = Path(directory) / "synthetic-receipts.json"
            raw = json.dumps(self.report).encode()
            report.write_bytes(raw)
            args = [sys.executable, "-B", str(SCRIPT), str(report), "--mode", "both",
                    "--sha256", sha256(raw).hexdigest(), "--auditor-sha256", AUDITOR]
            for name, pin in BINARIES.items():
                args.extend(("--binary-sha256", f"{name}={pin}"))
            positive = subprocess.run(args, capture_output=True, check=True, text=True)
            self.assertEqual(json.loads(positive.stdout)["checkedReceipts"], 4)
            duplicate = subprocess.run(args + args[-2:], capture_output=True, text=True)
            self.assertEqual(duplicate.returncode, 1)
            self.assertEqual(duplicate.stderr.strip(), READER["INVALID"])


if __name__ == "__main__":
    unittest.main()
