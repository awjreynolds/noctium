"""Offline checks for the retained staged verifier upgrade receipts."""
from contextlib import nullcontext, redirect_stdout
from functools import partial
import hashlib
import io
import json
from pathlib import Path
import runpy
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import Mock, patch

ROOT = Path(__file__).resolve().parents[1]
FIXTURE = runpy.run_path(str(ROOT / "tests/compiler_fixture.py"))
REPLAY = runpy.run_path(str(ROOT / "scripts/proofs/replay-staged-upgrade.py"))
RECORD = ROOT / "docs/development/sdk-staged-upgrade.json"
INVALID_RECEIPT = "invalid ScalarWitness finality evidence"


class RecoveryEntryTests(unittest.TestCase):
    def test_recovery_field_types(self):
        expected = {"submissions": 1, "terminalReplayMatched": True}
        check = REPLAY["check_recovery_entry"]
        check(expected, expected)
        for field, value in (("submissions", True), ("terminalReplayMatched", 1)):
            with self.assertRaisesRegex(ValueError, f"maintenance recovery {field}$"):
                check(expected | {field: value}, expected)


class CompilerDigestTests(unittest.TestCase):
    def setUp(self):
        self.enterContext(FIXTURE["inventory"](REPLAY["IDENTITY"]))
        self.digest = FIXTURE["digest"](REPLAY["IDENTITY"], ROOT)
        self.report = json.loads(RECORD.read_bytes()) | {
            "genesis": REPLAY["AUDIT"]["GENESIS"], "pins": REPLAY["PINS"],
            "compilerDigest": self.digest}

    def test_a_run_takes_the_compiler_from_its_bundles(self):
        bundles = Path(self.enterContext(tempfile.TemporaryDirectory()))
        external, prepare, environments = subprocess.run, Mock(), []

        def program(command, **options):
            if command[0] == "git":
                return external(command, **options)
            environments.append(options["env"])
            Path(options["env"]["NOCTIUM_STAGED_UPGRADE_REPORT"]).write_text(
                json.dumps(self.report["receipts"]))
            return subprocess.CompletedProcess(command, 0, f"test {REPLAY['CASE']} ... ok\n")

        counter = REPLAY["COUNTER"]
        self.enterContext(patch.dict(counter["FUNDS"], prepare_parameters=prepare))
        self.enterContext(patch.dict(counter, check_chain=Mock()))
        self.enterContext(patch.dict(
            counter["CHAIN"], disposable_node=lambda *_, **__: nullcontext("local")))
        self.enterContext(patch.dict(
            REPLAY["AUDIT"], capture_start=lambda _: self.report["start"]))
        self.enterContext(patch.object(subprocess, "run", side_effect=program))
        for name in REPLAY["PINS"]:
            (bundles / name).mkdir()

        def start(**digests):
            for name in REPLAY["PINS"]:
                (bundles / name / "manifest.json").write_text(json.dumps(
                    {"entries": [{"role": "source", "name": "tests/verifier-maintenance/prior/VerifierMaintenance.lean"}],
                     "compiler": {"sourceDigest": digests.get(name, self.digest)}}))
            return REPLAY["run"](bundles, bundles)

        self.assertEqual(start(), self.report)
        self.assertEqual([environment["MIDNIGHT_PP"] for environment in environments],
                         [str(bundles / "params")] * 2)
        for name in REPLAY["PINS"]:
            with self.subTest(name=name), self.assertRaisesRegex(
                    ValueError, "name different compilers"):
                start(**{name: "6" * 64})
        with self.assertRaisesRegex(ValueError, f"the bundles name compiler {'6' * 64}, but "):
            start(**dict.fromkeys(REPLAY["PINS"], "6" * 64))
        prepare.assert_called_once()

    def test_a_report_without_a_compiler_is_refused(self):
        report = self.report
        self.assertEqual(REPLAY["validate"](report), report["receipts"])
        with self.assertRaisesRegex(ValueError, "the record names no compiler digest"):
            REPLAY["validate"](report | {"compilerDigest": "a" * 40})
        del report["compilerDigest"]
        with self.assertRaisesRegex(ValueError, "the record names no compiler digest"):
            REPLAY["validate"](report)


class MadeUpRecoveries:
    def recovery_report(self):
        return self.report | {"recoveries": [
            {"transactionId": self.receipts[i]["transactionId"], "submissions": 1,
             "deploymentTransactionId": self.receipts[0]["transactionId"],
             "publicClientResumePhase": "AwaitingCas",
             "phaseAfterLostAcknowledgement": "Submitted", "childExitCode": 42,
             "terminalPhase": "Committed", "terminalReplayMatched": True, "recoverySubmissions": 0}
            for i in (2, 4)
        ]}

    def node_report(self):
        tip = self.receipts[-1]
        entries = [{key: self.receipts[i][key] for key in REPLAY["AUDIT"]["FIELDS"] | {"contractStateBytes"}}
                   for i in (2, 4)]
        base = self.recovery_report()
        base["recoveries"][0]["publicClientResumePhase"] = "Submitted"
        return base | {"nodeRecoveries": [
            {"accepted": dict(entry, resumePhase=recovery["publicClientResumePhase"], casRequests=1),
             "terminal": dict(entry, resumePhase="Committed", casRequests=0,
                              finalizedHeight=tip["finalizedHeight"], finalizedHash=tip["finalizedHash"])}
            for entry, recovery in zip(entries, base["recoveries"], strict=True)
        ]}


class RecordCheckTests(MadeUpRecoveries, unittest.TestCase):
    MODES = {
        "--check-recovery": ("RECOVERY", "rust"),
        "--check-node-recovery": ("NODE", "node"),
        "--check-installed-recovery": ("INSTALLED", "node"),
    }

    def made_up_record(self, mode):
        self.report = json.loads(RECORD.read_bytes()) | {
            "genesis": REPLAY["AUDIT"]["GENESIS"], "pins": REPLAY["PINS"], "compilerDigest": "a" * 64}
        self.receipts = self.report["receipts"]
        host = self.MODES[mode][1]
        record = self.node_report() if host == "node" else self.recovery_report()
        for entry in record["recoveries"]:
            entry["submissionHost"] = host
        if mode == "--check-installed-recovery":
            record["installedSdk"] = {
                "archiveSha256": "2" * 64, "nativeRuntimeSha256": "3" * 64,
                "files": dict.fromkeys(REPLAY["ARCHIVE"]["FILES"], "1" * 64)}
        return record

    def check(self, mode, record):
        raw, main, output = json.dumps(record).encode(), REPLAY["main"], io.StringIO()
        name, digest = self.MODES[mode][0], hashlib.sha256(raw).hexdigest()
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "made-up-record.json"
            path.write_bytes(raw)
            with patch.dict(main.__globals__, {f"{name}_RECORD": path, f"{name}_PIN": digest}), \
                    patch.object(sys, "argv", ["replay", mode]), redirect_stdout(output):
                main()
        self.assertEqual(json.loads(output.getvalue()), {
            "releaseCredit": False, "liveLedgerRun": False, "recordSha256": digest,
            "heights": [row["height"] for row in record["receipts"]]})

    def test_each_check_accepts_the_format_that_a_run_writes(self):
        for mode in self.MODES:
            with self.subTest(mode=mode):
                self.check(mode, self.made_up_record(mode))

    def test_each_check_refuses_a_recovery_without_its_own_submission_host(self):
        for mode, (_, host) in self.MODES.items():
            for i in range(2):
                for wrong in ("rust" if host == "node" else "node", "unknown", None, True):
                    record = self.made_up_record(mode)
                    record["recoveries"][i]["submissionHost"] = wrong
                    with self.subTest(mode=mode, i=i, wrong=wrong), self.assertRaisesRegex(
                            ValueError, "staged upgrade: submission host"):
                        self.check(mode, record)
                record = self.made_up_record(mode)
                del record["recoveries"][i]["submissionHost"]
                with self.subTest(mode=mode, i=i, wrong="missing"), self.assertRaisesRegex(
                        ValueError, "staged upgrade: submission host"):
                    self.check(mode, record)

    def test_the_installed_check_refuses_a_run_without_an_installed_sdk(self):
        record = self.made_up_record("--check-installed-recovery")
        del record["installedSdk"]
        with self.assertRaisesRegex(ValueError, "staged upgrade: missing installed SDK"):
            self.check("--check-installed-recovery", record)


class StagedUpgradeTests(MadeUpRecoveries, unittest.TestCase):
    def setUp(self):
        self.report = self.read_report()
        self.receipts = self.report["receipts"]

    @staticmethod
    def read_report():
        return json.loads(RECORD.read_bytes())

    def validate(self):
        return REPLAY["validate"](self.report)

    def test_retained_report(self):
        rows = self.validate()
        self.assertIs(self.report["releaseCredit"], False)
        self.assertEqual([row["event"] for row in rows], ["Deploy", "Call", "Maintain", "Call", "Maintain"])
        self.assertEqual(len({row["contractAddress"] for row in rows}), 1)

    def test_report_scope(self):
        self.validate()
        for field, value in (
            ("releaseCredit", True),
            ("releaseCredit", 0),
            ("genesis", self.report["start"]["blockHash"]),
            ("pins", {**self.report["pins"], "replacement": self.report["pins"]["prior"]}),
        ):
            with self.subTest(field=field, value=value):
                report = {**self.report, field: value}
                with self.assertRaisesRegex(ValueError, f"staged upgrade: scope {field}$"):
                    REPLAY["validate"](report)

    def test_retained_recovery_report(self):
        raw = REPLAY["RECOVERY_RECORD"].read_bytes()
        self.assertEqual(hashlib.sha256(raw).hexdigest(), REPLAY["RECOVERY_PIN"])
        report = json.loads(raw, object_pairs_hook=REPLAY["AUDIT"]["unique"])
        rows = REPLAY["validate_submission"](report, node=False)
        self.assertEqual([row["height"] for row in rows], ["4", "7", "10", "13", "16"])
        self.assertEqual([entry["transactionId"] for entry in report["recoveries"]],
                         [row["transactionId"] for row in rows if row["event"] == "Maintain"])

    def test_recovery_pin_rejects_reformatted_report(self):
        raw = REPLAY["RECOVERY_RECORD"].read_bytes()
        with self.assertRaisesRegex(ValueError, "record pin"):
            REPLAY["check_record"](raw + b" ", REPLAY["RECOVERY_PIN"], REPLAY["validate_recovery"])

    def test_archive_pin_checked_before_installation(self):
        with tempfile.TemporaryDirectory() as directory:
            work = Path(directory)
            source = work / "input.tgz"
            source.write_bytes(b"unexpected archive")
            with patch("subprocess.run", side_effect=AssertionError("unexpected install")) as command:
                with self.assertRaisesRegex(ValueError, "SDK archive pin"):
                    REPLAY["install_node_sdk"](work, source, "0" * 64, {})
                command.assert_not_called()

    def test_installed_recovery_checks_all_files_and_receipts(self):
        report = json.loads(REPLAY["NODE_RECORD"].read_bytes())
        files = dict.fromkeys(REPLAY["ARCHIVE"]["FILES"], "1" * 64)
        identity = {"archiveSha256": "2" * 64, "nativeRuntimeSha256": "3" * 64, "files": files}
        verify = partial(REPLAY["validate_submission"], node=True, installed=True)
        self.assertEqual(verify(report | {"installedSdk": identity}), report["receipts"])
        for change, text in (
            ({"files": {}}, "invalid SDK archive or installed files: inventory$"),
            ({"files": files | {"unknown": "4" * 64}}, "invalid SDK archive or installed files: inventory$"),
            ({"archiveSha256": "A" * 64}, "staged upgrade: installed SDK digest archiveSha256$"),
            ({"nativeRuntimeSha256": ""}, "staged upgrade: installed SDK digest nativeRuntimeSha256$"),
            ({"extra": "5" * 64}, "staged upgrade: installed SDK fields"),
        ):
            with self.subTest(fields=list(change)), self.assertRaisesRegex(ValueError, text):
                verify(report | {"installedSdk": identity | change})
        with self.assertRaisesRegex(ValueError, "Node recovery count"):
            verify(report | {"installedSdk": identity, "nodeRecoveries": []})

    def test_installed_run_is_independent_of_checkout_run(self):
        raw = REPLAY["INSTALLED_RECORD"].read_bytes()
        self.assertEqual(hashlib.sha256(raw).hexdigest(), REPLAY["INSTALLED_PIN"])
        report = json.loads(raw, object_pairs_hook=REPLAY["AUDIT"]["unique"])
        verify = REPLAY["validate_submission"]
        actual = verify(report, node=True, installed=True)
        checkout = verify(json.loads(REPLAY["NODE_RECORD"].read_bytes()), node=True)
        self.assertNotEqual(actual[0]["contractAddress"], checkout[0]["contractAddress"])
        self.assertTrue({row["transactionId"] for row in actual}.isdisjoint(
            {row["transactionId"] for row in checkout}))

    def test_retained_node_recovery(self):
        raw = REPLAY["NODE_RECORD"].read_bytes()
        self.assertEqual(hashlib.sha256(raw).hexdigest(), REPLAY["NODE_PIN"])
        report = json.loads(raw, object_pairs_hook=REPLAY["AUDIT"]["unique"])
        rows = REPLAY["validate_submission"](report, node=True)
        self.assertEqual([row["event"] for row in rows], ["Deploy", "Call", "Maintain", "Call", "Maintain"])
        self.assertEqual([pair["accepted"]["resumePhase"] for pair in report["nodeRecoveries"]],
                         ["Submitted", "AwaitingCas"])

    def proposal_report(self):
        return json.loads(REPLAY["PROPOSAL_RECORD"].read_bytes())

    def test_retained_proposal_runs_are_independent(self):
        addresses, transactions = set(), set()
        for name, installed in (("PROPOSAL", False), ("INSTALLED_PROPOSAL", True)):
            raw = REPLAY[name + "_RECORD"].read_bytes()
            self.assertEqual(hashlib.sha256(raw).hexdigest(), REPLAY[name + "_PIN"])
            report = json.loads(raw, object_pairs_hook=REPLAY["AUDIT"]["unique"])
            rows = REPLAY["validate_proposal"](report, installed=installed)
            addresses.add(rows[0]["contractAddress"])
            transactions.update(row["transactionId"] for row in rows)
        self.assertEqual((len(addresses), len(transactions)), (2, 10))

    def test_proposal_binds_both_changes_to_their_states(self):
        verify = REPLAY["validate_proposal"]
        receipts = self.proposal_report()["receipts"]
        self.assertEqual(verify(self.proposal_report()), receipts)
        for i in range(2):
            for field, value in (
                ("profile", "other"), ("counter", i + 1), ("counter", bool(i)), ("counter", float(i)),
                ("action", {"kind": "rotate"}), ("verifierChanges", [{}]),
                ("currentStateSha256", receipts[0]["contractStateSha256"]),
                ("expectedStateSha256", receipts[2 * i + 1]["contractStateSha256"]),
                ("approvals", ["approval.sign.v1"]), ("approvals", []),
                ("locksContract", not i), ("locksContract", i),
            ):
                report = self.proposal_report()
                report["recoveries"][i]["proposal"][field] = value
                with self.subTest(i=i, field=field, value=value), self.assertRaisesRegex(
                        ValueError, f"proposal subject {field}$"):
                    verify(report)

    def test_proposal_requires_every_live_refusal(self):
        for i in range(2):
            for skipped in self.proposal_report()["recoveries"][i]["proposal"]["refusals"]:
                report = self.proposal_report()
                report["recoveries"][i]["proposal"]["refusals"].remove(skipped)
                with self.subTest(i=i, skipped=skipped), self.assertRaisesRegex(ValueError, "proposal subject refusals$"):
                    REPLAY["validate_proposal"](report)

    def test_proposal_rejects_another_authority_or_malformed_values(self):
        for i in range(2):
            key = self.proposal_report()["recoveries"][i]["proposal"]["authorityKeyHex"]
            for field, value, label in (
                ("authorityKeyHex", key[:-64] + "a" * 64, "proposal authority"),
                ("authorityKeyHex", key.upper(), "proposal authority"),
                ("authorityKeyHex", key[-64:], "proposal authority"),
                ("ttl", 1800, "proposal ttl"), ("ttl", "01800", "proposal ttl"), ("ttl", "0", "proposal ttl"),
                ("ttl", "1800", "finalized ttl"), ("signingBytesSha256", "0" * 64, "signing digest"),
                ("signingBytesSha256", None, "signing digest"), ("signingBytesHex", None, "signing bytes"),
                ("signingBytesHex", "00", "signing bytes"),
                ("signatureHex", "00", "proposal fields"),
            ):
                report = self.proposal_report()
                report["recoveries"][i]["proposal"][field] = value
                with self.subTest(i=i, field=field, value=value), self.assertRaisesRegex(ValueError, label):
                    REPLAY["validate_proposal"](report)

    def test_proposal_matches_the_finalized_ttl_and_signing_bytes(self):
        verify = REPLAY["validate_proposal"]
        for i in range(2):
            report = self.proposal_report()
            for entry in report["recoveries"]:
                entry["proposal"]["ttl"] = str(int(entry["proposal"]["ttl"]) + 1)
            with self.subTest(i=i), self.assertRaisesRegex(ValueError, "finalized ttl"):
                verify(report)
            report = self.proposal_report()
            proposal = report["recoveries"][i]["proposal"]
            flipped = proposal["signingBytesHex"][:-1] + ("1" if proposal["signingBytesHex"][-1] == "0" else "0")
            proposal["signingBytesHex"] = flipped
            with self.subTest(i=i), self.assertRaisesRegex(ValueError, "signing digest"):
                verify(report)
            other = self.proposal_report()["recoveries"][1 - i]["extrinsicHex"]
            for value, reason in ((other, "digest"), ("", "digest"), ("0", "encoding"),
                                  ("zz", "hex"), (None, "encoding"), (7, "encoding")):
                report = self.proposal_report()
                report["recoveries"][i]["extrinsicHex"] = value
                with self.subTest(i=i, value=str(value)[:8]), self.assertRaisesRegex(
                        ValueError, f"maintenance extrinsic {reason}$"):
                    verify(report)

    def test_proposals_are_distinct_and_share_one_owner(self):
        report = self.proposal_report()
        first, second = (entry["proposal"] for entry in report["recoveries"])
        for field in ("signingBytesHex", "signingBytesSha256"):
            second[field] = first[field]
        with self.assertRaisesRegex(ValueError, "proposal sequence"):
            REPLAY["validate_proposal"](report)

    def test_checkout_run_records_its_native_libraries(self):
        verify = REPLAY["validate_proposal"]
        identity = self.proposal_report()["checkoutSdk"]
        for change in ({"addonSha256": "A" * 64}, {"nativeRuntimeSha256": None}, {"extra": "1" * 64}):
            with self.subTest(change=change), self.assertRaisesRegex(ValueError, "checkout SDK"):
                verify(self.proposal_report() | {"checkoutSdk": identity | change})
        report = self.proposal_report()
        del report["checkoutSdk"]
        with self.assertRaisesRegex(ValueError, "checkout SDK"):
            verify(report)
        with tempfile.TemporaryDirectory() as directory:
            paths = {name: Path(directory) / name for name in ("NOCTIUM_REPLAY_ADDON", "NOCTIUM_REPLAY_RUNTIME")}
            for name, path in paths.items():
                path.write_text(name)
            self.assertEqual(REPLAY["checkout_identity"]({name: str(path) for name, path in paths.items()}), {
                "addonSha256": hashlib.sha256(b"NOCTIUM_REPLAY_ADDON").hexdigest(),
                "nativeRuntimeSha256": hashlib.sha256(b"NOCTIUM_REPLAY_RUNTIME").hexdigest()})

    def test_proposal_evidence_keeps_the_recovery_checks(self):
        verify = REPLAY["validate_proposal"]
        for i in range(2):
            report = self.proposal_report()
            report["recoveries"][i]["submissions"] = 2
            with self.assertRaisesRegex(ValueError, "maintenance recovery submissions$"):
                verify(report)
            report = self.proposal_report()
            report["recoveries"][i]["submissionHost"] = "rust"
            with self.assertRaisesRegex(ValueError, "submission host"):
                verify(report)
            report = self.proposal_report()
            report["nodeRecoveries"][i]["accepted"]["casRequests"] = 2
            with self.assertRaisesRegex(ValueError, "private commit"):
                verify(report)
            report = self.proposal_report()
            del report["recoveries"][i]["proposal"]
            with self.assertRaisesRegex(ValueError, "missing proposal"):
                verify(report)
        report = self.proposal_report()
        for entry in report["recoveries"]:
            entry["submissionHost"] = "rust"
        with self.assertRaisesRegex(ValueError, "submission host"):
            verify(report)
        with self.assertRaisesRegex(ValueError, "missing installed SDK"):
            verify(self.proposal_report(), installed=True)
        # Prepared submissions keep their own evidence shape.
        report = self.proposal_report()
        del report["checkoutSdk"]
        with self.assertRaisesRegex(ValueError, "maintenance recovery fields$"):
            REPLAY["validate_submission"](report, node=True)

    def browser_report(self):
        # The retained Node proposals supply real states, signing bytes and extrinsics.
        # Only the browser fields are synthetic. This is not evidence of a browser run.
        report = json.loads(REPLAY["INSTALLED_PROPOSAL_RECORD"].read_bytes())
        rows, entries = report["receipts"], []
        fields = REPLAY["AUDIT"]["FIELDS"] | {"contractStateBytes"}
        for i, old in zip((2, 4), report["recoveries"], strict=True):
            seen = {key: rows[i][key] for key in fields}
            entries.append({
                "transactionId": rows[i]["transactionId"], "deploymentTransactionId": rows[0]["transactionId"],
                "submissionHost": "browser", "submissions": 1, "chrome": "141.0.7390.54",
                "proposal": old["proposal"], "extrinsicHex": old["extrinsicHex"],
                "accepted": dict(seen, resumePhase="Submitted", casRequests=1),
                "terminal": dict(seen, resumePhase="Committed", casRequests=0),
            })
        files = report["installedSdk"]["files"]
        return {key: report[key] for key in REPLAY["SCOPE"]} | {
            "recoveries": entries, "installedSdk": {"archiveSha256": "2" * 64, "files": files}}

    def test_browser_proposal_requires_one_broadcast_and_two_fresh_recoveries(self):
        verify = REPLAY["validate_browser_proposal"]
        self.assertEqual(verify(self.browser_report()), self.browser_report()["receipts"])
        for i in range(2):
            for field, value, label in (
                ("submissionHost", "node", "browser submission submissionHost$"), ("submissions", 0, "browser submission submissions$"),
                ("submissions", 2, "browser submission submissions$"), ("submissions", True, "browser submission submissions$"),
                ("transactionId", "a" * 64, "browser submission transactionId$"),
                ("deploymentTransactionId", "a" * 64, "browser submission deploymentTransactionId$"),
                ("chrome", "", "browser version format$"), ("chrome", None, "browser version format$"),
                ("chrome", "1.2.3.4", "browser version mismatch$"), ("ownerKeyHex", "00", "browser recovery fields"),
            ):
                report = self.browser_report()
                report["recoveries"][i][field] = value
                with self.subTest(i=i, field=field, value=value), self.assertRaisesRegex(ValueError, label):
                    verify(report)
            for phase, field, value, label in (
                ("accepted", "resumePhase", "Committed", "private commit"),
                ("accepted", "resumePhase", "AwaitingCas", "private commit"),
                ("accepted", "casRequests", 0, "private commit"), ("accepted", "casRequests", True, "private commit"),
                ("terminal", "resumePhase", "Submitted", "private commit"),
                ("terminal", "casRequests", 1, "private commit"),
                ("terminal", "extrinsicIndex", 9, "recovery inclusion"),
                ("accepted", "contractStateBytes", 1, "recovery inclusion"),
                ("accepted", "attemptId", "a" * 64, "recovery receipt fields"),
            ):
                report = self.browser_report()
                report["recoveries"][i][phase][field] = value
                with self.subTest(i=i, phase=phase, field=field), self.assertRaisesRegex(ValueError, label):
                    verify(report)

    def test_rehearsal_without_chrome_is_not_browser_evidence(self):
        report = self.browser_report()
        for entry in report["recoveries"]:
            entry["chrome"] = "0.0.0.0"
        with self.assertRaisesRegex(ValueError, "browser version format$"):
            REPLAY["validate_browser_proposal"](report)

    def test_browser_heads_never_move_back(self):
        for i in range(2):
            report = self.browser_report()
            entry = report["recoveries"][i]["accepted"]
            entry.update(finalizedHeight=str(int(entry["finalizedHeight"]) + 1), finalizedHash="b" * 64)
            with self.subTest(i=i), self.assertRaisesRegex(ValueError, "browser head"):
                REPLAY["validate_browser_proposal"](report)

    def test_browser_proposal_keeps_the_change_and_scope_checks(self):
        verify = REPLAY["validate_browser_proposal"]
        for i in range(2):
            refusals = self.browser_report()["recoveries"][i]["proposal"]["refusals"]
            for skipped in refusals:
                report = self.browser_report()
                report["recoveries"][i]["proposal"]["refusals"].remove(skipped)
                with self.subTest(i=i, skipped=skipped), self.assertRaisesRegex(ValueError, "proposal subject refusals$"):
                    verify(report)
            report = self.browser_report()
            report["recoveries"][i]["extrinsicHex"] = report["recoveries"][1 - i]["extrinsicHex"]
            with self.assertRaisesRegex(ValueError, "maintenance extrinsic digest$"):
                verify(report)
        report = self.browser_report()
        for bad in (report["recoveries"][:1], [], None):
            with self.subTest(entries=bad), self.assertRaisesRegex(ValueError, "browser recovery count"):
                verify(report | {"recoveries": bad})
        identity = report["installedSdk"]
        verify(report)
        for change, text in (
            ({"archiveSha256": "A" * 64}, "staged upgrade: browser SDK archive digest$"),
            ({"files": {}}, "invalid SDK archive or installed files: inventory$"),
            ({"nativeRuntimeSha256": "1" * 64}, "staged upgrade: browser SDK fields$"),
        ):
            with self.subTest(change=list(change)), self.assertRaisesRegex(ValueError, text):
                verify(report | {"installedSdk": identity | change})
        for extra in ({"nodeRecoveries": []}, {"checkoutSdk": {}}):
            with self.subTest(extra=list(extra)), self.assertRaisesRegex(ValueError, "browser evidence"):
                verify(report | extra)
        with self.assertRaisesRegex(ValueError, "scope releaseCredit$"):
            verify(report | {"releaseCredit": True})

    def test_downloaded_browser_report_can_be_checked_offline(self):
        script = ROOT / "scripts/proofs/replay-staged-upgrade.py"
        report = self.browser_report()
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "report.json"
            command = [sys.executable, "-B", str(script), "--check-browser-report", str(path)]
            raw = json.dumps(report)
            path.write_text(raw)
            result = json.loads(subprocess.run(command, capture_output=True, text=True, check=True).stdout)
            self.assertEqual(result["recordSha256"], hashlib.sha256(raw.encode()).hexdigest())
            self.assertIs(result["liveLedgerRun"], False)
            report["recoveries"][1]["submissions"] = 2
            path.write_text(json.dumps(report))
            refused = subprocess.run(command, check=False, capture_output=True, text=True)
            self.assertNotEqual(refused.returncode, 0)
            self.assertIn("staged upgrade: browser submission", refused.stderr)

    def browser_runner(self):
        directory = ROOT / "sdk/web/tests"
        with patch.object(sys, "path", [str(directory), *sys.path]):
            return runpy.run_path(str(directory / "run-maintenance.py"))

    def test_browser_checks_restored_keys_before_proposing(self):
        worker = (ROOT / "sdk/web/tests/maintenance-replay.mjs").read_text()
        restore = worker.index("const target = await openTarget(config, journal)")
        proposal = worker.index("authorizeBrowserMaintenance(", restore)
        parameters = REPLAY["COUNTER"]["FUNDS"]["SRS"][9]
        self.assertIn(f'target.checkKeys(await asset("./srs"), 9, "{parameters}")',
                      worker[restore:proposal])

    def test_browser_runner_counts_broadcasts_and_hides_failure_details(self):
        runner = self.browser_runner()
        agent = "Mozilla/5.0 HeadlessChrome/141.0.0.0 Safari/537.36"
        self.assertEqual(runner["report"]({"proposal": {}}, agent, 1),
                         {"proposal": {}, "submissions": 1, "chrome": "141.0.0.0"})
        # The page cannot supply its own count or version.
        self.assertEqual(runner["report"]({"submissions": 1, "chrome": "9"}, agent, 2),
                         {"submissions": 2, "chrome": "141.0.0.0"})
        for result, name in (({"error": "submit"}, "submit"), ({"error": "secret 00ff"}, "page"),
                             ({"error": None}, "page"), ({}, "agent")):
            with self.subTest(result=result), self.assertRaisesRegex(
                    SystemExit, f"^browser_maintenance_{name}_failed$"):
                runner["report"](result, "Node.js/24", 1)

        class Provider:
            stdin, stdout = io.BytesIO(), io.BytesIO(b"{}\n" * 4)

        relay = runner["Relay"](Provider)
        for operation in ("chain.snapshot.v1", "chain.submit.v1", "chain.observe.v1", "chain.submit.v1"):
            relay.reply("/provider", json.dumps({"operation": operation}).encode(), agent)
        self.assertEqual(relay.submissions, 2)
        with self.assertRaisesRegex(ValueError, "invalid provider response"):
            relay.reply("/provider", b"{}", agent)

    def test_browser_runner_relays_only_signing_bytes_and_signatures(self):
        relay = self.browser_runner()["Relay"](None)
        sign = lambda body: relay.reply("/sign", body, "")
        output = io.StringIO()
        with patch.object(sys, "stdin", io.StringIO("abcd\n\nnot hex\n")), redirect_stdout(output):
            self.assertEqual(json.loads(sign(b'{"signingBytesHex":"0a"}')), {"signatureHex": "abcd"})
            for label in ("empty reply", "malformed reply", "closed input"):
                with self.subTest(label=label), self.assertRaisesRegex(ValueError, "missing owner signature"):
                    sign(b'{"signingBytesHex":"0a"}')
            for body, text in (
                (b'{"signingBytesHex":""}', "invalid signing request"),
                (b'{"signingBytesHex":"0A"}', "invalid signing request"),
                (b'{"signingBytesHex":"0a","key":1}', "invalid signing request"),
                (b'{"signingBytesHex":"0a","signingBytesHex":"0b"}', "duplicate result field"),
                (b'[]', "expected an object"),
            ):
                with self.subTest(body=body), self.assertRaisesRegex(ValueError, text):
                    sign(body)
        self.assertEqual(output.getvalue(), '{"signingBytesHex": "0a"}\n' * 4)

    def test_live_browser_mode_needs_chrome_and_a_pinned_archive(self):
        script = str(ROOT / "scripts/proofs/replay-staged-upgrade.py")
        bundles, archive = ["--live-browser-proposal", "."], ["--sdk-archive", ".", "--sdk-sha256", "0"]
        for arguments, message in (
            (bundles + archive, "require each other"),
            (["--live", ".", "--chrome", "."], "require each other"),
            (bundles + ["--chrome", "."], "requires --sdk-archive"),
            (bundles + ["--chrome", ".", "--sdk-archive", "."], "require each other"),
        ):
            with self.subTest(arguments=arguments):
                result = subprocess.run([sys.executable, "-B", script, *arguments],
                                        check=False, capture_output=True, text=True)
                self.assertEqual(result.returncode, 2)
                self.assertIn(message, result.stderr)

    def test_node_recovery_matches_both_inclusions(self):
        report = self.node_report()
        verify = REPLAY["validate_node_recovery"]
        self.assertEqual(verify(report), self.receipts)
        entries = report["nodeRecoveries"]
        for bad in (entries[:1], entries * 2):
            with self.subTest(entries=bad), self.assertRaisesRegex(ValueError, "Node recovery count"):
                verify(report | {"nodeRecoveries": bad})
        for bad in (entries[::-1], [entries[0]] * 2):
            with self.subTest(entries=bad), self.assertRaisesRegex(ValueError, "private commit"):
                verify(report | {"nodeRecoveries": bad})
        for i in range(2):
            fields, inclusion = "recovery receipt fields", "recovery inclusion"
            shared = "invalid ScalarWitness finality evidence"
            for key, value, text in (
                ("attemptId", "a" * 64, fields), ("contractStateBytes", True, fields),
                ("extrinsicIndex", entries[i]["terminal"]["extrinsicIndex"] + 1, inclusion),
                ("transactionId", self.receipts[1]["transactionId"], inclusion),
                ("event", "Call", shared + ": receipt event$"), ("contractStateSha256", "a" * 64, shared + ": state digest$"),
            ):
                altered = self.node_report()
                altered["nodeRecoveries"][i]["terminal"][key] = value
                with self.subTest(i=i, key=key), self.assertRaisesRegex(ValueError, text):
                    verify(altered)

    def test_only_accepted_recovery_can_commit(self):
        for phase, invalid in (("accepted", (0, 2, True)), ("terminal", (1, False))):
            for count in invalid:
                report = self.node_report()
                report["nodeRecoveries"][0][phase]["casRequests"] = count
                with self.subTest(phase=phase, count=count), self.assertRaisesRegex(ValueError, "private commit"):
                    REPLAY["validate_node_recovery"](report)
        report = self.node_report()
        report["nodeRecoveries"][1]["accepted"]["resumePhase"] = "Committed"
        with self.assertRaisesRegex(ValueError, "private commit"):
            REPLAY["validate_node_recovery"](report)

    def test_node_recovery_requires_finality_after_lock(self):
        report = self.node_report()
        entry = report["nodeRecoveries"][0]["terminal"]
        entry.update(finalizedHeight=entry["height"], finalizedHash=entry["blockHash"])
        with self.assertRaisesRegex(ValueError, "Node head"):
            REPLAY["validate_node_recovery"](report)
        tip = self.receipts[-1]
        entry.update(finalizedHeight=tip["finalizedHeight"], finalizedHash="a" * 64)
        with self.assertRaisesRegex(ValueError, "Node head"):
            REPLAY["validate_node_recovery"](report)

    def test_maintenance_recovery_requires_both_matching_attempts(self):
        report = self.recovery_report()
        self.assertEqual(REPLAY["validate_recovery"](report), self.receipts)
        entries = report["recoveries"]
        for invalid, text in (
            (entries[::-1], "staged upgrade: maintenance recovery transactionId$"),
            (entries[:1], "staged upgrade: recovery count"),
            (entries + entries, "staged upgrade: recovery count"),
            ([entries[0]] * 2, "staged upgrade: maintenance recovery transactionId$"),
        ):
            with self.subTest(entries=invalid), self.assertRaisesRegex(ValueError, text):
                REPLAY["validate_recovery"](report | {"recoveries": invalid})
        with self.assertRaisesRegex(ValueError, "missing recovery evidence"):
            REPLAY["validate_recovery"](self.report)

    def test_recovery_rejects_wrong_phase_retries_and_unexpected_fields(self):
        for i in range(2):
            for field, value in (
                ("transactionId", self.receipts[1]["transactionId"]),
                ("deploymentTransactionId", self.receipts[1]["transactionId"]),
                ("submissions", 2), ("submissions", True), ("recoverySubmissions", 1),
                ("recoverySubmissions", False), ("childExitCode", 0), ("childExitCode", 42.0),
                ("phaseAfterLostAcknowledgement", "Prepared"), ("terminalPhase", "AwaitingCas"),
                ("publicClientResumePhase", "Committed"), ("terminalReplayMatched", False), ("terminalReplayMatched", 1), ("unexpected", 1),
            ):
                report = self.recovery_report()
                report["recoveries"][i][field] = value
                with self.subTest(i=i, field=field, value=value), self.assertRaisesRegex(
                        ValueError, "maintenance recovery " + ("fields" if field == "unexpected" else field) + "$"):
                    REPLAY["validate_recovery"](report)

    def test_incomplete_history(self):
        self.receipts.pop()
        with self.assertRaisesRegex(ValueError, "staged upgrade: receipt count"):
            self.validate()

    def test_wrong_event_for_stage(self):
        self.receipts[2]["event"] = "Call"
        with self.assertRaisesRegex(ValueError, INVALID_RECEIPT + ": receipt event$"):
            self.validate()

    def test_state_length(self):
        self.receipts[1]["contractStateBytes"] -= 1
        with self.assertRaisesRegex(ValueError, "staged upgrade: state size"):
            self.validate()

    def test_state_hex(self):
        self.validate()
        row = self.receipts[1]
        row["contractStateHex"] = "zz" + row["contractStateHex"][2:]
        with self.assertRaisesRegex(ValueError, "^staged upgrade: state hex$"):
            self.validate()

    def test_state_encoding_is_canonical(self):
        row = self.receipts[1]
        row["contractStateHex"] = row["contractStateHex"].upper()
        with self.assertRaisesRegex(ValueError, "staged upgrade: state bytes"):
            self.validate()

    def test_state_digest_binds_receipt_to_state(self):
        row = self.receipts[1]
        state = row["contractStateHex"]
        row["contractStateHex"] = ("1" if state[0] == "0" else "0") + state[1:]
        with self.assertRaisesRegex(ValueError, INVALID_RECEIPT + ": state digest$"):
            self.validate()

    def test_rejects_receipt_from_another_contract(self):
        self.receipts[3]["contractAddress"] = self.receipts[0]["transactionId"]
        with self.assertRaisesRegex(ValueError, "staged upgrade: contract address$"):
            self.validate()

    def test_inclusion_must_follow_previous_finalization(self):
        self.receipts[2]["finalizedHeight"] = self.receipts[3]["height"]
        self.receipts[2]["finalizedHash"] = self.receipts[2]["transactionId"]
        with self.assertRaisesRegex(ValueError, "staged upgrade: inclusion order$"):
            self.validate()

    def test_rejects_reused_start_or_genesis_hash(self):
        for block_hash in (self.report["start"]["blockHash"], self.report["genesis"]):
            with self.subTest(block_hash=block_hash):
                report = self.read_report()
                report["receipts"][0].update(blockHash=block_hash, finalizedHash=block_hash)
                with self.assertRaisesRegex(ValueError, "staged upgrade: reused start or genesis$"):
                    REPLAY["validate"](report)

    def test_rejects_duplicate_receipts_across_nonadjacent_stages(self):
        first = self.receipts[0]
        for fields, reason in (
            ({"transactionId": first["transactionId"]}, "transaction"),
            ({"extrinsicHash": first["extrinsicHash"]}, "extrinsic"),
            ({"blockHash": first["blockHash"], "finalizedHash": first["blockHash"]}, "block"),
        ):
            with self.subTest(fields=fields):
                report = self.read_report()
                report["receipts"][-1].update(fields)
                with self.assertRaisesRegex(ValueError, INVALID_RECEIPT + f": reused {reason}$"):
                    REPLAY["validate"](report)


if __name__ == "__main__":
    unittest.main()
