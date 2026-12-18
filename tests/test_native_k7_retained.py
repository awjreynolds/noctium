"""Offline checks for registered audit pairs and separate synthetic mutation cases."""
from copy import deepcopy
import hashlib
import json
from pathlib import Path
import runpy
import subprocess
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
DOCS = ROOT / "docs/development"
CHECK = runpy.run_path(str(ROOT / "scripts/proofs/check-native-k7-audit.py"))
review = CHECK["review"]
BASE = (DOCS / "native-k7-audit-2026-12-18.json").read_bytes()
BASE_PIN = "82543efd477ff67da8665c41b74cf47c0962deb7d8324edc49e601f296d67e97"
SDK = (DOCS / "sdk-scalar-audit-2026-12-18.json").read_bytes()
SDK_PIN = "a7952cb72f4daeed117576c5859886a3c09381e23cb1c16f4c961f969c862e53"


class RegisteredNativeK7(unittest.TestCase):
    def test_three_host_projection_requires_explicit_matching_package(self):
        full = (DOCS / "native-k7-all-2026-12-18.json").read_bytes()
        for chosen, omitted in (("swift", "android"), ("android", "swift")):
            record = json.loads(full)
            for field in ("starts", "receipts", "recovery"):
                del record[field][omitted]
            for key in list(record["binaries"]):
                if key.startswith(omitted):
                    del record["binaries"][key]
            raw = json.dumps(record).encode()
            pin = hashlib.sha256(raw).hexdigest()
            result = review(raw, pin, single_mobile=chosen)
            self.assertEqual(result["nativeHosts"], sorted(["rust", "cpp", chosen]))
            self.assertEqual((result["comparedDeployments"], result["comparedReceipts"]), (3, 6))
            for options in ({}, {"single_mobile": omitted}, {"single_mobile": "unknown"},
                            {"single_mobile": chosen, "base_only": True},
                            {"single_mobile": chosen, "drop_package_submit": True}):
                with self.subTest(options=options), self.assertRaises(ValueError):
                    review(raw, pin, **options)
            for field in ("binaries", "starts", "receipts", "recovery"):
                mixed = dict(record, **{field: json.loads(full)[field]})
                data = json.dumps(mixed).encode()
                with self.subTest(field=field), self.assertRaises(ValueError):
                    review(data, hashlib.sha256(data).hexdigest(), single_mobile=chosen)

    def test_only_reviewed_host_and_sdk_report_pairings(self):
        directory = ROOT / "sdk/typescript/test"
        sys.path.insert(0, str(directory))
        try:
            registration = runpy.run_path(str(directory / "check-k7-hosts.py"))
        finally:
            sys.path.pop(0)
        sdk = registration["SDK"]
        distinct = registration["distinct_receipts"]
        pairs = list(json.loads(BASE)["receipts"].values())
        self.assertEqual(distinct(pairs), {"deployments": 2, "receipts": 4})
        for key in ("contractAddress", "extrinsicHash", "transactionId"):
            changed = deepcopy(pairs)
            for role in ("deployment", "call"):
                changed[1][role][key] = pairs[0][role][key]
            with self.subTest(reused=key), self.assertRaises(registration["HISTORY"]["EvidenceError"]):
                distinct(changed)
        check = registration["native_controls"]
        progress = sdk["head_report"]("progress")
        pin = sdk["HEAD_REPORTS"]["progress"]
        result = check(progress, pin, base_only=False, drop_package_submit=True)
        self.assertEqual((result["comparedDeployments"], result["comparedReceipts"], result["nativeRefusals"]),
                         (8, 16, 48))
        for base, loss in [(True, False), (True, True), (False, False)]:
            with self.assertRaises(registration["HISTORY"]["EvidenceError"]):
                check(progress, pin, base_only=base, drop_package_submit=loss)
        for base_only, name, hosts, refusals in (
            (True, "audit", ["cpp", "rust"], 20),
            (False, "delayed", ["android", "cpp", "rust", "swift"], 42),
        ):
            raw, pin = sdk["head_report"](name), sdk["HEAD_REPORTS"][name]
            result = check(raw, pin, base_only=base_only)
            self.assertEqual(result["nativeHosts"], hosts)
            self.assertEqual(result["comparedDeployments"], len(hosts) + 4)
            self.assertEqual(result["comparedReceipts"], 2 * (len(hosts) + 4))
            self.assertEqual(result["nativeRefusals"], refusals)
            self.assertEqual(result["sdkAuditSha256"], pin)
            self.assertIs(result["releaseApproved"], False)
            with self.assertRaises(registration["HISTORY"]["EvidenceError"]):
                check(raw, pin, base_only=not base_only)
            with self.assertRaises(ValueError):
                check(raw + b" ", pin, base_only=base_only)


    def test_journal_receipts_join_without_reusing_native_identities(self):
        for name in ("journal-rejection", "terminal-loss", "terminal-crossed", "terminal-node-crossed"):
            with self.subTest(report=name):
                self.check_journal_receipts(name)

    def check_journal_receipts(self, name):
        raw = CHECK["SDK"]["head_report"](name)
        pin = CHECK["SDK"]["HEAD_REPORTS"][name]
        result = review(BASE, BASE_PIN, sdk_raw=raw, sdk_pin=pin, base_only=True)
        self.assertEqual(result["sdkAuditSha256"], pin)
        self.assertEqual((result["comparedDeployments"], result["comparedReceipts"]), (6, 12))
        self.assertIs(result["releaseApproved"], False)

        native = json.loads(BASE)["receipts"]["rust"]
        for key in ("contractAddress", "transactionId", "extrinsicHash"):
            journal = json.loads(raw)
            for role, receipt in journal["publicReceipts"]["normal"]["node"].items():
                receipt[key] = native[role][key]
            crossed, crossed_pin = fixture(journal)
            with self.subTest(reused=key), self.assertRaisesRegex(ValueError, "invalid retained K7 audit"):
                review(BASE, BASE_PIN, sdk_raw=crossed, sdk_pin=crossed_pin, base_only=True)


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def fixture(record):
    # Deliberately pin each mutation so its schema must stand on its own.
    raw = json.dumps(record, sort_keys=True).encode()
    return raw, sha(raw)


def synthetic(*, loss=False):
    data = json.loads(BASE)
    del data["callbacksPerHost"], data["recoveredSameTransactionAfterLostAcknowledgement"]
    data.update(recoveredSameTransaction=True, recovery={
        name: dict(boundary="lostSubmitAcknowledgement", callbacks=5) for name in ("rust", "cpp")
    })
    packages = ("androidLossAar", "androidLossApk", "swiftLossRuntime", "swiftLossTests") if loss else (
        "androidAar", "androidApk", "swiftRuntime", "swiftTests")
    for key in packages:
        data["binaries"][key] = sha(key.encode())
    for host, platform in (("android", "AOSP Android 35 ARM64 emulator"), ("swift", "macOS arm64")):
        data["recovery"][host] = dict(boundary="acknowledgedSubmit", platform=platform, seedless=True)
        if loss:
            data["recovery"][host].update(boundary="lostSubmitAcknowledgement", callSubmitDispatches=1)
        data["starts"][host] = dict(height="0", blockHash=CHECK["FINALITY"]["GENESIS"])
        pair = deepcopy(data["receipts"]["rust"])
        for row in pair.values():
            for key in ("transactionId", "extrinsicHash", "contractAddress", "blockHash", "finalizedHash"):
                row[key] = sha((host + row[key]).encode())
        data["receipts"][host] = pair
    return data


def synthetic_progress():
    # Test the schema against the rebuilt package without claiming a new live run.
    sdk = json.loads(SDK)
    sdk.update(sdkSupplementSha256="91ddd2aabeb05b1db9d1210aafad406e7c3d5e6b5ef262761957f8f09e4f0e03",
               staleJournalRevisionRejectedOnBothHosts=True, preparedProgressInterruptedOnBothHosts=True,
               committedProgressInterruptedOnBothHosts=True)
    build = sdk["buildSha256"]
    build.update(archive="b5d821ab40a19997e4337195e25aab432959ace33625c75dab3e3687043a5a61",
                 transactionCore="eee3411a09e64f6fb06b1d24d2c8a77eb6f133baf83c9748d2186f276d907a18",
                 browserAdapter="344ab7c65ea45e5ff5b095b2e20301b0175b06ad81d7834fe4c35bc254beb1b7",
                 nodeWorker="3f5c8280f8eaf204ca90e98aec6f59debe79bab027197c405acdc39ebdf48eb8",
                 browserWorker="19124b73f3b0e3cc351e27cb3fd7f78eff3b383346f7647b89fddbb4e9aa545a")
    build["installedFiles"]["typescript/dist/transaction.js"] = build["transactionCore"]
    build["installedFiles"]["README.md"] = "bdf351d2e658edc41e4549199500431b2ad28ad1ac42b2290d115a93c02481b5"
    return sdk


class RetainedNativeK7(unittest.TestCase):
    def setUp(self):
        self.data = synthetic()

    def refuse(self, data, sdk=None, **options):
        raw, pin = fixture(data)
        if sdk is not None:
            options["sdk_raw"], options["sdk_pin"] = fixture(sdk)
        with self.assertRaisesRegex(ValueError, "^invalid retained K7 audit$"):
            review(raw, pin, **options)

    def test_package_loss_requires_explicit_exclusive_mode(self):
        data = synthetic(loss=True)
        raw, pin = fixture(data)
        expected = dict(nativeAuditSha256=pin, nativeHosts=["android", "cpp", "rust", "swift"],
                        comparedDeployments=4, comparedReceipts=8, releaseApproved=False)
        self.assertEqual(review(raw, pin, drop_package_submit=True), expected)
        self.refuse(data)
        self.refuse(data, base_only=True)
        self.refuse(self.data, drop_package_submit=True)
        self.refuse(json.loads(BASE), base_only=True, drop_package_submit=True)
        self.refuse(data, base_only=True, drop_package_submit=True)
        for bad in (None, 0, 1, "true"):
            self.refuse(data if bad else self.data, drop_package_submit=bad)
        scratch = ROOT / "build/experiments"
        scratch.mkdir(parents=True, exist_ok=True)
        with tempfile.TemporaryDirectory(dir=scratch) as directory:
            path = Path(directory) / "synthetic.json"
            path.write_bytes(raw)
            command = [sys.executable, "-B", ROOT / "scripts/proofs/check-native-k7-audit.py", path,
                       "--sha256", pin, "--drop-package-submit"]
            result = subprocess.run(command, capture_output=True, check=True)
            self.assertEqual(json.loads(result.stdout), expected)
            combined = subprocess.run(command + ["--base-only"], capture_output=True)
            self.assertEqual(combined.returncode, 2)

    def test_package_loss_requires_exact_recovery_and_distinct_binaries(self):
        loss = synthetic(loss=True)
        for host in ("android", "swift"):
            changes = [dict(callSubmitDispatches=n) for n in (True, 1.0, 0, 2, "1", None)]
            changes.extend([dict(boundary="acknowledgedSubmit"), dict(platform="physical device"),
                            dict(seedless=1), dict(callbacks=5), dict(privateJournal="private-sentinel")])
            for change in changes:
                data = deepcopy(loss)
                data["recovery"][host].update(change)
                self.refuse(data, drop_package_submit=True)
            for key in loss["recovery"][host]:
                data = deepcopy(loss)
                del data["recovery"][host][key]
                self.refuse(data, drop_package_submit=True)
            data = deepcopy(loss)
            data["recovery"][host] = self.data["recovery"][host]
            self.refuse(data, drop_package_submit=True)
        for host in ("rust", "cpp"):
            for change in (dict(callbacks=4), dict(boundary="acknowledgedSubmit"), dict(callSubmitDispatches=1)):
                data = deepcopy(loss)
                data["recovery"][host].update(change)
                self.refuse(data, drop_package_submit=True)
        for key in ("androidLossAar", "androidLossApk", "swiftLossRuntime", "swiftLossTests"):
            data = deepcopy(loss)
            data["binaries"][key] = data["binaries"]["runtime"]
            self.refuse(data, drop_package_submit=True)
            del data["binaries"][key]
            self.refuse(data, drop_package_submit=True)
            old = key.replace("Loss", "")
            data["binaries"][old] = self.data["binaries"][old]
            self.refuse(data, drop_package_submit=True)
            data["binaries"][key] = loss["binaries"][key]
            self.refuse(data, drop_package_submit=True)
        self.refuse(dict(loss, binaries=self.data["binaries"]), drop_package_submit=True)
        self.refuse(dict(self.data, binaries=loss["binaries"]))

    def test_progress_requires_both_probes_and_matching_build(self):
        sdk = synthetic_progress()
        native = synthetic(loss=True)
        raw, pin = fixture(sdk)
        result = review(*fixture(native), sdk_raw=raw, sdk_pin=pin, drop_package_submit=True)
        self.assertEqual((result["comparedDeployments"], result["comparedReceipts"]), (8, 16))
        self.assertEqual(result["sdkAuditSha256"], pin)
        self.assertIs(result["releaseApproved"], False)
        for key in ("preparedProgressInterruptedOnBothHosts", "committedProgressInterruptedOnBothHosts",
                    "staleJournalRevisionRejectedOnBothHosts", "sdkSupplementSha256"):
            changed = deepcopy(sdk)
            del changed[key]
            self.refuse(native, changed, drop_package_submit=True)
            for bad in (False, 1, "true"):
                self.refuse(native, dict(sdk, **{key: bad}), drop_package_submit=True)
        historical = json.loads(CHECK["SDK"]["head_report"]("delayed"))
        for key in ("nodeWorker", "browserWorker", "archive", "browserAdapter", "installedFiles"):
            changed = deepcopy(sdk)
            changed["buildSha256"][key] = historical["buildSha256"][key]
            self.refuse(native, changed, drop_package_submit=True)
        self.refuse(native, dict(sdk, sdkSupplementSha256=historical["sdkSupplementSha256"]), drop_package_submit=True)
        self.refuse(native, dict(historical, preparedProgressInterruptedOnBothHosts=True,
                                 committedProgressInterruptedOnBothHosts=True), drop_package_submit=True)
        self.refuse(native, dict(sdk, privateJournal="private-sentinel"), drop_package_submit=True)
        native["receipts"]["android"]["call"]["transactionId"] = sdk["publicReceipts"]["normal"]["node"]["call"]["transactionId"]
        self.refuse(native, sdk, drop_package_submit=True)

    def test_closed_counts_and_scope(self):
        for base, raw, pin, hosts in (
            (True, BASE, BASE_PIN, ["cpp", "rust"]),
            (False, *fixture(self.data), ["android", "cpp", "rust", "swift"]),
        ):
            for combined in (False, True):
                options = dict(sdk_raw=SDK, sdk_pin=SDK_PIN) if combined else {}
                count = len(hosts) + (4 if combined else 0)
                expected = dict(nativeAuditSha256=pin, nativeHosts=hosts, comparedDeployments=count,
                                comparedReceipts=2 * count, releaseApproved=False)
                if combined:
                    expected["sdkAuditSha256"] = SDK_PIN
                self.assertEqual(review(raw, pin, base_only=base, **options), expected)
            with self.assertRaises(ValueError):
                review(raw, pin, base_only=not base)

    def test_sdk_application_and_recovery_sources_cannot_be_crossed(self):
        for field, other in (("application", "recovery"), ("recovery", "application")):
            sdk = json.loads(SDK)
            build = sdk["buildSha256"]
            self.assertNotEqual(build[field], build[other])
            build[field] = build[other]
            raw, pin = fixture(sdk)
            with self.subTest(field=field), self.assertRaisesRegex(ValueError, "^invalid retained K7 audit$"):
                review(BASE, BASE_PIN, sdk_raw=raw, sdk_pin=pin, base_only=True)

    def test_pins_are_mandatory_even_for_valid_replacements(self):
        raw, pin = fixture(self.data)
        reordered = deepcopy(self.data)
        for key in ("receipts", "starts"):
            d = reordered[key]
            d["swift"], d["android"] = d["android"], d["swift"]
        altered = deepcopy(self.data)
        altered["binaries"]["swiftTests"] = "e" * 64
        for source, digest in ((raw + b" ", pin), (fixture(reordered)[0], pin), (fixture(altered)[0], pin),
                               (raw, None), (raw, pin.upper()), (self.data, pin), (raw, BASE_PIN)):
            with self.assertRaises(ValueError):
                review(source, digest)
        for options in (dict(sdk_pin=SDK_PIN), dict(sdk_raw=SDK), dict(sdk_raw=SDK + b" ", sdk_pin=SDK_PIN),
                        dict(sdk_raw=json.loads(SDK), sdk_pin=SDK_PIN), dict(base_only=0)):
            with self.assertRaises(ValueError):
                review(raw, pin, **options)

    def test_duplicate_keys_and_private_fields_are_refused_without_echo(self):
        raw, _ = fixture(self.data)
        duplicate = raw.replace(b'"event": "Call"', b'"event":"Call","event":"Call"', 1)
        self.assertNotEqual(duplicate, raw)
        for bad in (duplicate, b"private-sentinel", b"[]", b"\xff"):
            with self.assertRaisesRegex(ValueError, "^invalid retained K7 audit$"):
                review(bad, sha(bad))
        for path in ((), ("binaries",), ("starts", "cpp"), ("recovery", "android"),
                     ("receipts", "swift"), ("receipts", "rust", "deployment")):
            data = deepcopy(self.data)
            row = data
            for key in path:
                row = row[key]
            row["privateJournal"] = "private-sentinel"
            self.refuse(data)

    def test_operation_binary_and_host_coverage(self):
        for field in ("profile", "entrypoint", "genesis", "manifestSha256", "parametersSha256",
                      "circuitSha256", "impactSha256", "witnessControlSha256"):
            self.refuse(dict(self.data, **{field: "9" * 64}))
        for field, bad in (("k", 7.0), ("preflightOnly", 0), ("preflightOnly", True),
                           ("privateValueMatchedAfterFinality", 1), ("recoveredSameTransaction", False),
                           ("callbacksPerHost", 5), ("recoveredSameTransactionAfterLostAcknowledgement", True)):
            self.refuse(dict(self.data, **{field: bad}))
        for section in ("starts", "receipts", "binaries", "recovery"):
            for key in self.data[section]:
                data = deepcopy(self.data)
                del data[section][key]
                self.refuse(data)
        for key in self.data["binaries"]:
            for bad in (None, "A" * 64, "a" * 63, "0" * 64):
                data = deepcopy(self.data)
                data["binaries"][key] = bad
                self.refuse(data)
        data = deepcopy(self.data)
        data["binaries"]["cpp"] = data["binaries"]["rust"]
        self.refuse(data)
        data["binaries"]["cpp"] = "a" * 64
        data["binaries"]["auditor"] = "b" * 64
        self.refuse(data, json.loads(SDK))

    def test_recovery_claims_are_host_specific(self):
        for name in self.data["recovery"]:
            mobile = name in ("android", "swift")
            cases = (dict(boundary="lostSubmitAcknowledgement"), dict(seedless=1),
                     dict(platform="physical device"), dict(callbacks=5)) if mobile else (
                         dict(boundary="acknowledgedSubmit"), dict(callbacks=5.0), dict(callbacks=4), dict(seedless=True))
            for change in cases:
                data = deepcopy(self.data)
                data["recovery"][name].update(change)
                self.refuse(data)

    def test_starts_inclusion_and_public_state(self):
        for host, pair in self.data["receipts"].items():
            for key, bad in (("height", pair["deployment"]["height"]), ("height", 0),
                             ("blockHash", pair["call"]["blockHash"])):
                data = deepcopy(self.data)
                data["starts"][host][key] = bad
                self.refuse(data)
            for role in pair:
                for key, bad in (("height", "01"), ("finalizedHeight", "1"), ("extrinsicIndex", True),
                                 ("contractStateSha256", "0" * 64), ("contractAddress", "1" * 64),
                                 ("event", "Failed"), ("intentId", "2" * 64)):
                    data = deepcopy(self.data)
                    data["receipts"][host][role][key] = bad
                    self.refuse(data)

    def test_disjoint_native_and_sdk_actions(self):
        sdk = json.loads(SDK)
        for combined in (False, True):
            other = sdk["publicReceipts"]["normal"]["browser"] if combined else self.data["receipts"]["cpp"]
            for field in ("transactionId", "extrinsicHash", "contractAddress"):
                data = deepcopy(self.data)
                target = data["receipts"]["swift"]
                target["deployment"][field] = other["call"][field]
                if field == "contractAddress":
                    target["call"][field] = other["call"][field]
                self.refuse(data, sdk if combined else None)

    def test_sdk_identity_recovery_and_redaction(self):
        sdk = json.loads(SDK)
        for key, bad in (("operation", "TypedWitness.PairWitness.claim"), ("releaseApproved", 0),
                         ("proofProfileSha256", "0" * 64), ("localnetProjectionSha256", "0" * 64),
                         ("stalePrivateRevisionRejectedOnBothHosts", 1), ("journal", "private-sentinel")):
            self.refuse(self.data, dict(sdk, **{key: bad}))
        for field in ("scalarDevelopmentEdition", "proofParameters", "receiptAuditor", "binding"):
            changed = deepcopy(sdk)
            changed["buildSha256"][field] = "a" * 64
            self.refuse(self.data, changed)
        for section in ("startHeads", "publicReceipts", "finalizedHeads"):
            changed = deepcopy(sdk)
            del changed[section]["dropped"]["node"]
            self.refuse(self.data, changed)

    def test_delayed_driver_claim_requires_both_workers_and_supplement(self):
        # Synthetic schema check only. Never register this record as a live run.
        sdk = json.loads(SDK)
        sdk.update(sdkSupplementSha256="26c228792b82233b6cb79d7b4ca5fd8e3eda749a78a5f738c7fc1f85d2428a40",
                   staleJournalRevisionRejectedOnBothHosts=True)
        sdk["buildSha256"].update(
            nodeWorker="3fcb133824b952b6892c577a372387552dfc025b94fb63c49b2f5235bbe99bbd",
            browserWorker="8582128bf9606c45afd8f963980f1600e84547ee5a5f256be22e98c52e963767")
        raw, pin = fixture(sdk)
        summary = review(*fixture(self.data), sdk_raw=raw, sdk_pin=pin)
        self.assertEqual(summary["comparedReceipts"], 16)
        for key in ("nodeWorker", "browserWorker"):
            changed = deepcopy(sdk)
            changed["buildSha256"][key] = json.loads(SDK)["buildSha256"][key]
            self.refuse(self.data, changed)
        for key in ("sdkSupplementSha256", "staleJournalRevisionRejectedOnBothHosts"):
            changed = deepcopy(sdk)
            del changed[key]
            self.refuse(self.data, changed)
        for bad in (False, 1, "true"):
            self.refuse(self.data, dict(sdk, staleJournalRevisionRejectedOnBothHosts=bad))


if __name__ == "__main__":
    unittest.main()
