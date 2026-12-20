"""Offline controls for current and retained SDK journal-rejection evidence."""
from copy import deepcopy
from hashlib import sha256
from itertools import permutations
import json
from pathlib import Path
import runpy
import sys
import unittest
from unittest.mock import patch

ROOT = next(parent for parent in Path(__file__).resolve().parents
            if (parent / "sdk/typescript/test/replay_corpus.py").is_file())
with patch.object(sys, "path", [str(ROOT / "tests"), str(ROOT / "sdk/typescript/test"), *sys.path]):
    SDK = runpy.run_path(str(ROOT / "sdk/typescript/test/check-scalar-profile.py"))
    import replay_corpus as corpus
    from replay_host import journal_passed
    from replay_build import compare_build

WORKERS = {
    "nodeWorker": ROOT / "sdk/node/tests/localnet-replay.mjs",
    "browserWorker": ROOT / "sdk/web/tests/transaction-replay.mjs",
}
PROGRESS_FLAGS = (
    "preparedProgressInterruptedOnBothHosts",
    "committedProgressInterruptedOnBothHosts",
    "staleJournalRevisionRejectedOnBothHosts",
)


def report(name):
    raw = SDK["head_report"](name)
    if sha256(raw).hexdigest() != SDK["HEAD_REPORTS"][name]:
        raise ValueError(f"unexpected retained {name} report")
    return json.loads(raw)


class RetainedBuild(unittest.TestCase):
    def test_build_comparison_is_separate_from_live_evidence(self):
        current = report(corpus.NAMED_CRASH_NAME)
        build, protocols, versions = (current[key] for key in ("buildSha256", "protocolVersions", "toolVersions"))
        operation = json.dumps(json.loads(SDK["RECORD"].read_bytes())[0]["operationProfile"],
                               separators=(",", ":")).encode()
        result = compare_build(build, protocols, versions, operation)
        self.assertEqual(result["recordSha256"], SDK["HEAD_REPORTS"][corpus.NAMED_CRASH_NAME])
        self.assertEqual((result["buildInputs"], result["installedFiles"]), (32, 26))
        self.assertIs(result["liveLedgerRun"], False)
        self.assertIs(result["releaseApproved"], False)
        self.assertNotIn("publicReceipts", result)
        for key in build:
            with self.subTest(missing=key), self.assertRaisesRegex(ValueError, "buildSha256"):
                compare_build({k: v for k, v in build.items() if k != key}, protocols, versions, operation)
        for changed in (report("recovery-dispatch")["buildSha256"], report("wallet-cancel")["buildSha256"],
                        report(corpus.STAGED_REFUSAL_NAME)["buildSha256"],
                        report(corpus.RETAINED_TARGET_NAME)["buildSha256"],
                        report(corpus.TRANSACTION_HOST_NAME)["buildSha256"],
                        report(corpus.TARGET_REUSE_NAME)["buildSha256"],
                        report(corpus.FOLLOWUP_NAME)["buildSha256"],
                        report(corpus.CALL_HOST_NAME)["buildSha256"],
                        report(corpus.INTERRUPTED_NAME)["buildSha256"],
                        report(corpus.PROCESS_NAME)["buildSha256"],
                        report(corpus.CRASH_NAME)["buildSha256"],
                        report(corpus.MAP_CRASH_NAME)["buildSha256"],
                        report(corpus.PROCESSOR_CRASH_NAME)["buildSha256"],
                        dict(build, nodeContractRequest="0" * 64),
                        dict(build, extra="unknown"),
                        dict(build, installedFiles={**build["installedFiles"], "README.md": "0" * 64})):
            with self.assertRaisesRegex(ValueError, "buildSha256"):
                compare_build(changed, protocols, versions, operation)
        for version in (True, 1.0, 2):
            with self.assertRaisesRegex(ValueError, "protocolVersions"):
                compare_build(build, dict(protocols, abiVersion=version), versions, operation)
        with self.assertRaisesRegex(ValueError, "toolVersions"):
            compare_build(build, protocols, dict(versions, node="0.0.0"), operation)
        with self.assertRaisesRegex(ValueError, "operation profile"):
            compare_build(build, protocols, versions, operation + b" ")


class BrowserJournalVerdict(unittest.TestCase):
    def test_requires_every_observed_counter_and_no_extra_fields(self):
        result = {
            "passed": True, "submittedWriters": 1, "firstPersistRetries": 3, "revisionRefusals": 17,
            "retained": 2, "crossedRejected": 6, "competingRetries": 4,
            "competingRefusals": 6, "terminalRefusals": 12, "workerRecoveries": 2,
        }
        self.assertTrue(journal_passed(result))
        for bad in [None, [], {"passed": True}, dict(result, extra="private")]:
            self.assertFalse(journal_passed(bad))
        for key, value in result.items():
            with self.subTest(key=key):
                self.assertFalse(journal_passed({k: v for k, v in result.items() if k != key}))
                for wrong in [value - 1, value + 1, float(value), str(value), None, False]:
                    self.assertFalse(journal_passed({**result, key: wrong}))
        self.assertFalse(journal_passed(dict(result, passed=1)))


class WorkerPinSeparation(unittest.TestCase):
    def test_live_worker_validation_rejects_the_historical_browser(self):
        live = {name: sha256(path.read_bytes()).hexdigest() for name, path in WORKERS.items()}
        corpus.verify_replay_workers(live)
        old = report("read-guard")["buildSha256"]
        self.assertNotEqual(live["browserWorker"], old["browserWorker"])
        with self.assertRaisesRegex(ValueError, "unexpected SDK replay worker"):
            corpus.verify_replay_workers(dict(live, browserWorker=old["browserWorker"]))

    def test_historical_reports_do_not_follow_a_live_worker_update(self):
        cases = (
            ("progress", corpus.progress_fields),
            ("bootstrap", lambda summary: corpus.progress_fields(summary, bootstrap=True)),
            ("read-guard", corpus.read_guard_fields),
        )
        live = dict(corpus.REPLAY_WORKERS, browserWorker="1" * 64, nodeWorker="2" * 64)
        with patch.dict(corpus.REPLAY_WORKERS, live):
            corpus.verify_replay_workers(live)
            for name, validate in cases:
                with self.subTest(report=name):
                    summary = report(name)
                    validate(summary)
                    crossed = deepcopy(summary)
                    crossed["buildSha256"]["browserWorker"] = live["browserWorker"]
                    with self.assertRaises(ValueError):
                        validate(crossed)


class JournalRejectionReport(unittest.TestCase):
    def setUp(self):
        self.read_guard = report("read-guard")
        self.journal = report("journal-rejection")

    def test_projection_preserves_read_guard_edition_scope(self):
        projection = corpus.audit_fields(self.journal, bootstrap=True, read_guard_edition=True)
        with self.assertRaises(ValueError):
            corpus.audit_fields(self.journal, bootstrap=True, current_edition=True)
        self.assertEqual(
            corpus.journal_rejection_fields(self.journal),
            dict(projection, sdkSupplementSha256=self.journal["sdkSupplementSha256"],
                 **dict.fromkeys(PROGRESS_FLAGS, True)),
        )
        self.assertNotEqual(self.journal["publicReceipts"], self.read_guard["publicReceipts"])

    def test_crossed_artifact_and_worker_pins_fail_on_both_reports(self):
        for validate, summary, other in (
            (corpus.journal_rejection_fields, self.journal, self.read_guard),
            (corpus.read_guard_fields, self.read_guard, self.journal),
        ):
            for keys in (
                ("browserWorker",),
                ("browserAdapter",),
                ("archive",),
                ("installedFiles",),
                ("browserWorker", "browserAdapter", "archive", "installedFiles"),
            ):
                with self.subTest(check=validate.__name__, keys=keys):
                    original = summary["buildSha256"]
                    substituted = other["buildSha256"]
                    self.assertTrue(all(original[key] != substituted[key] for key in keys))
                    crossed = deepcopy(summary)
                    crossed["buildSha256"].update((key, substituted[key]) for key in keys)
                    with self.assertRaises(ValueError):
                        validate(crossed)

    def test_retained_journal_report_does_not_follow_a_live_worker_update(self):
        expected = corpus.journal_rejection_fields(self.journal)
        live = dict(corpus.REPLAY_WORKERS, browserWorker="1" * 64, nodeWorker="2" * 64)
        with patch.dict(corpus.REPLAY_WORKERS, live):
            corpus.verify_replay_workers(live)
            with self.assertRaisesRegex(ValueError, "unexpected SDK replay worker"):
                corpus.verify_replay_workers(self.journal["buildSha256"])
            self.assertEqual(corpus.journal_rejection_fields(self.journal), expected)

    def test_required_progress_claims_are_strict_booleans(self):
        for field in PROGRESS_FLAGS:
            missing = self.journal.copy()
            del missing[field]
            with self.subTest(field=field, mode="missing"), self.assertRaises(ValueError):
                corpus.journal_rejection_fields(missing)
            for invalid in (False, 1, "true"):
                with self.subTest(field=field, invalid=invalid), self.assertRaises(ValueError):
                    corpus.journal_rejection_fields(dict(self.journal, **{field: invalid}))


class TerminalLossReport(unittest.TestCase):
    def test_retained_terminal_family_dispatch_uses_both_workers(self):
        names = ("journal-rejection", "terminal-loss", "terminal-crossed", "terminal-node-crossed")
        node_crossed_name = "terminal-node-crossed"
        records = {name: report(name) for name in names}
        node_crossed = corpus.TERMINAL_NODE_CROSSED_WORKERS
        chrome_crossed = records["terminal-crossed"]["buildSha256"]
        self.assertIn(node_crossed_name, corpus.RETAINED_SCENARIO_NAMES)
        self.assertEqual(node_crossed["browserWorker"], chrome_crossed["browserWorker"])
        self.assertNotEqual(node_crossed["nodeWorker"], chrome_crossed["nodeWorker"])

        with patch.dict(corpus.REPLAY_WORKERS, dict.fromkeys(WORKERS, "0" * 64)):
            for name, summary in records.items():
                self.assertEqual(corpus.retained_receipt_fields(summary),
                                 corpus.retained_receipt_fields(summary, expected=name))
                for other in names:
                    if other != name:
                        with self.subTest(report=name, expected=other), self.assertRaises(ValueError):
                            corpus.retained_receipt_fields(summary, expected=other)

        mixed = deepcopy(records["terminal-loss"])
        # Neither report uses the new Node worker with the old terminal-loss browser worker.
        mixed["buildSha256"]["nodeWorker"] = node_crossed["nodeWorker"]
        for expected in (None, "terminal-loss", node_crossed_name):
            with self.subTest(expected=expected), self.assertRaises(ValueError):
                corpus.retained_receipt_fields(mixed, expected=expected)

    def test_coherent_terminal_downgrade_cannot_rebind_the_retained_report(self):
        terminal_name = "terminal-node-crossed"
        older_name = "journal-rejection"
        terminal = report(terminal_name)
        older = report(older_name)
        downgraded = deepcopy(terminal)
        for name in WORKERS:
            downgraded["buildSha256"][name] = older["buildSha256"][name]
        del downgraded[corpus.TERMINAL_LOSS_CLAIM]

        # A complete older worker pair plus its own claim set reaches the older
        # structural validator. The terminal receipts do not acquire that history.
        self.assertIs(corpus.retained_receipt_fields(terminal, expected=terminal_name)[corpus.TERMINAL_LOSS_CLAIM],
                      True)
        projection = corpus.retained_receipt_fields(downgraded, expected=older_name)
        self.assertEqual(projection["publicReceipts"], terminal["publicReceipts"])
        self.assertNotIn(corpus.TERMINAL_LOSS_CLAIM, projection)
        with self.assertRaises(ValueError):
            corpus.retained_receipt_fields(downgraded, expected=terminal_name)

        raw = json.dumps(downgraded, sort_keys=True).encode()
        for name in (terminal_name, older_name):
            with self.subTest(name=name), self.assertRaisesRegex(ValueError, "unreviewed SDK qualification"):
                SDK["check_qualification"](Path("unused-for-pin-check"), raw, name)

    def test_terminal_crossed_requires_the_new_browser_and_same_node_worker(self):
        old = report("terminal-loss")
        new = report("terminal-crossed")
        field = corpus.TERMINAL_LOSS_CLAIM
        self.assertIs(corpus.terminal_crossed_fields(new)[field], True)
        for key in ("archive", "installedFiles", "nodeWorker"):
            self.assertEqual(old["buildSha256"][key], new["buildSha256"][key])
        for invalid in (False, 1, "true", None):
            with self.subTest(invalid=invalid), self.assertRaises(ValueError):
                corpus.terminal_crossed_fields({**new, field: invalid})
        for validate, original, other in (
            (corpus.terminal_crossed_fields, new, old),
            (corpus.terminal_loss_fields, old, new),
        ):
            crossed = deepcopy(original)
            crossed["buildSha256"]["browserWorker"] = other["buildSha256"]["browserWorker"]
            with self.subTest(check=validate.__name__), self.assertRaises(ValueError):
                validate(crossed)

    def test_one_package_but_distinct_drivers(self):
        before = report("journal-rejection")
        after = report("terminal-loss")
        for field in ("archive", "installedFiles", "browserAdapter"):
            self.assertEqual(before["buildSha256"][field], after["buildSha256"][field])
        for validate, original, other in (
            (corpus.terminal_loss_fields, after, before),
            (corpus.journal_rejection_fields, before, after),
        ):
            validate(original)
            for worker in WORKERS:
                crossed = deepcopy(original)
                crossed["buildSha256"][worker] = other["buildSha256"][worker]
                with self.subTest(worker=worker, check=validate.__name__), self.assertRaises(ValueError):
                    validate(crossed)

    def test_terminal_claim_requires_exact_true_and_new_workers(self):
        field = corpus.TERMINAL_LOSS_CLAIM
        terminal = report("terminal-loss")
        self.assertIs(corpus.terminal_loss_fields(terminal)[field], True)
        del terminal[field]
        with self.assertRaises(ValueError):
            corpus.terminal_loss_fields(terminal)
        for invalid in (1, False, "true", None):
            with self.subTest(value=invalid), self.assertRaises(ValueError):
                corpus.terminal_loss_fields({**terminal, field: invalid})
        with self.assertRaises(ValueError):
            corpus.journal_rejection_fields({**report("journal-rejection"), field: True})


class StagedRefusalReport(unittest.TestCase):
    def test_refusal_requires_explicit_true_and_a_distinct_worker_pair(self):
        old = report("recovery-dispatch")
        new = report(corpus.STAGED_REFUSAL_NAME)
        claim = corpus.STAGED_REFUSAL_CLAIM
        self.assertEqual(old["buildSha256"]["archive"], new["buildSha256"]["archive"])
        self.assertIs(corpus.staged_refusal_fields(new)[claim], True)
        self.assertNotIn(claim, corpus.retained_receipt_fields(old, expected="recovery-dispatch"))
        for invalid in (False, 1, "true", None):
            with self.subTest(invalid=invalid), self.assertRaises(ValueError):
                corpus.staged_refusal_fields({**new, claim: invalid})
        without = new.copy()
        del without[claim]
        with self.assertRaises(ValueError):
            corpus.staged_refusal_fields(without)
        for worker in WORKERS:
            self.assertNotEqual(new["buildSha256"][worker], old["buildSha256"][worker])
            with self.subTest(worker=worker), self.assertRaises(ValueError):
                crossed = deepcopy(new)
                crossed["buildSha256"][worker] = old["buildSha256"][worker]
                corpus.retained_receipt_fields(crossed, expected=corpus.STAGED_REFUSAL_NAME)
        with patch.dict(corpus.REPLAY_WORKERS, old["buildSha256"]):
            corpus.retained_receipt_fields(new, expected=corpus.STAGED_REFUSAL_NAME)

    def test_retained_application_pins_only_accept_their_edition(self):
        check = SDK["check_qualification_inputs"]
        for name in ("recovery-dispatch", corpus.STAGED_REFUSAL_NAME):
            build = report(name)["buildSha256"]
            other = corpus.STAGED_REFUSAL_NAME if name == "recovery-dispatch" else "recovery-dispatch"
            check(build, build["binding"], historical=True, name=name)
            with self.subTest(name=name), self.assertRaisesRegex(ValueError, "changed qualification inputs"):
                check(build, build["binding"], historical=True, name=other)


class RetainedTargetReport(unittest.TestCase):
    def test_native_audit_selects_the_validated_sdk_scenario(self):
        native = runpy.run_path(str(ROOT / "scripts/proofs/check-native-k7-audit.py"))
        for name in (corpus.RETAINED_TARGET_NAME, corpus.STAGED_REFUSAL_NAME, "recovery-dispatch"):
            with self.subTest(scenario=name):
                summary = report(name)
                _, profile, rows = native["subject"]()
                receipts = native["sdk_pairs"](summary, summary["buildSha256"]["receiptAuditor"], profile, rows)
                self.assertEqual(len(receipts), 4)

    def test_refusal_requires_its_own_build_and_literal_claim(self):
        name = corpus.RETAINED_TARGET_NAME
        current = report(name)
        earlier = report(corpus.STAGED_REFUSAL_NAME)
        claim = corpus.STAGED_REFUSAL_CLAIM
        check = corpus.retained_target_fields
        self.assertIs(check(current)[claim], True)
        self.assertIs(corpus.retained_receipt_fields(earlier, expected=corpus.STAGED_REFUSAL_NAME)[claim], True)
        for prior in (earlier, report("recovery-dispatch")):
            with self.assertRaises(ValueError):
                corpus.retained_receipt_fields({**prior, claim: True}, expected=name)
        for bad in (False, 1, "true", None):
            with self.subTest(claim=bad), self.assertRaises(ValueError):
                check({**current, claim: bad})
        missing = current.copy()
        del missing[claim]
        with self.assertRaises(ValueError):
            check(missing)
        with self.assertRaises(ValueError):
            check({**current, "buildSha256": {**current["buildSha256"], "nodeContractRequest": "0" * 64}})
        with patch.dict(corpus.REPLAY_WORKERS, earlier["buildSha256"]):
            corpus.retained_receipt_fields(current, expected=name)

    def test_application_and_recovery_pins_are_scoped_to_the_retained_build(self):
        name = corpus.RETAINED_TARGET_NAME
        old_name = "recovery-dispatch"
        build = report(name)["buildSha256"]
        old_build = report(old_name)["buildSha256"]
        check = SDK["check_qualification_inputs"]
        check(build, build["binding"], historical=True, name=name)
        for candidate, selected in (
            (old_build, name),
            (build, old_name),
            ({**build, "application": old_build["application"]}, name),
            ({**build, "recovery": "0" * 64}, name),
        ):
            with self.subTest(scenario=selected), self.assertRaisesRegex(ValueError, "changed qualification inputs"):
                check(candidate, candidate["binding"], historical=True, name=selected)

        # A later live source change must not update the historical target pins.
        current_read = Path.read_bytes

        def changed_source(path):
            if path.name in {"app.ts", "recover.ts"}:
                return b"changed live source"
            return current_read(path)

        historical = {
            None: json.loads(SDK["QUALIFICATION"].read_bytes())["buildSha256"],
            **{scenario: report(scenario)["buildSha256"] for scenario in SDK["HEAD_REPORTS"]},
        }
        with patch.object(Path, "read_bytes", changed_source):
            for scenario, retained in historical.items():
                with self.subTest(scenario=scenario):
                    check(retained, retained["binding"], historical=True, name=scenario)
            with self.assertRaisesRegex(ValueError, "changed qualification inputs"):
                check(build, build["binding"])


class TransactionHostReport(unittest.TestCase):
    def setUp(self):
        self.name = corpus.TRANSACTION_HOST_NAME
        self.summary = report(self.name)
        self.build = self.summary["buildSha256"]
        self.prior = report(corpus.RETAINED_TARGET_NAME)

    def test_scope_and_exact_receipt_digest_in_native_audit(self):
        native = runpy.run_path(str(ROOT / "scripts/proofs/check-native-k7-audit.py"))
        _, profile, rows = native["subject"]()
        auditor = self.build["receiptAuditor"]
        pin = SDK["HEAD_REPORTS"][self.name]
        check = native["sdk_pairs"]
        self.assertEqual(len(check(self.summary, auditor, profile, rows, pin=pin)), 4)
        for wrong in (None, SDK["HEAD_REPORTS"][corpus.RETAINED_TARGET_NAME]):
            with self.assertRaises(ValueError):
                check(self.summary, auditor, profile, rows, pin=wrong)
        for edit in ({"scope": "release"}, {"releaseApproved": 0}, {"releaseApproved": True},
                     {"unreviewedOnBothHosts": True}):
            with self.subTest(edit=edit), self.assertRaises(ValueError):
                check({**self.summary, **edit}, auditor, profile, rows, pin=pin)

    def test_qualification_pins_are_independent_of_live_sources(self):
        fields = ("application", "recovery")
        check = SDK["check_qualification_inputs"]
        prior = self.prior["buildSha256"]
        read = Path.read_bytes

        def changed_sources(path):
            if path.name in {"app.ts", "recover.ts"}:
                return b"later live proof source"
            return read(path)

        with patch.object(Path, "read_bytes", changed_sources):
            check(self.build, self.build["binding"], historical=True, name=self.name)
            check(prior, prior["binding"], historical=True, name=corpus.RETAINED_TARGET_NAME)
            for field in fields:
                with self.subTest(field=field), self.assertRaisesRegex(ValueError, "changed qualification inputs"):
                    check({**self.build, field: "0" * 64}, self.build["binding"], historical=True, name=self.name)

    def test_build_shape_and_retained_workers_are_independent(self):
        prior_build = self.prior["buildSha256"]
        old_name = corpus.RETAINED_TARGET_NAME
        with patch.dict(corpus.REPLAY_WORKERS, prior_build), patch.dict(corpus.TRANSACTION_HOST_WORKERS, prior_build):
            corpus.retained_receipt_fields(self.summary, expected=self.name)
            corpus.retained_receipt_fields(self.prior, expected=old_name)
        self.assertEqual(len(self.build["installedFiles"]), 26)
        self.assertEqual(len(prior_build["installedFiles"]), 24)
        chunks = [name for name in self.build if name.startswith("web/chunk-")]
        self.assertEqual(len(chunks), 2)
        self.assertEqual(sum(name.startswith("web/chunk-") for name in prior_build), 1)
        for changed in (
            {key: value for key, value in self.build.items() if key != chunks[0]},
            {**self.build, "installedFiles": prior_build["installedFiles"]},
            {**self.build, "transactionHost": "0" * 64},
        ):
            with self.assertRaises(ValueError):
                corpus.retained_receipt_fields({**self.summary, "buildSha256": changed}, expected=self.name)

    def test_observed_controls_must_be_literal_true(self):
        fields = corpus.retained_receipt_fields(self.summary, expected=self.name)
        controls = [key for key in fields if key.endswith("OnBothHosts")]
        self.assertEqual(len(controls), 11)
        for field in controls:
            missing = {key: value for key, value in self.summary.items() if key != field}
            for changed in (missing, {**self.summary, field: False}, {**self.summary, field: 1}):
                with self.subTest(field=field), self.assertRaises(ValueError):
                    corpus.retained_receipt_fields(changed, expected=self.name)


    def test_staged_witness_cancellation_requires_literal_true(self):
        flag = "stagedWitnessCancelledOnBothHosts"
        self.assertIs(corpus.transaction_host_fields(self.summary)[flag], True)
        missing = self.summary.copy()
        del missing[flag]
        with self.assertRaisesRegex(ValueError, "invalid SDK audit corpus"):
            corpus.transaction_host_fields(missing)
        for value in (False, 1, "true", None):
            with self.subTest(value=value), self.assertRaisesRegex(ValueError, "invalid SDK audit corpus"):
                corpus.transaction_host_fields({**self.summary, flag: value})
        for name in (corpus.RETAINED_TARGET_NAME, corpus.STAGED_REFUSAL_NAME):
            historical = report(name)
            self.assertNotIn(flag, historical)
            self.assertNotIn(flag, corpus.retained_receipt_fields(historical, expected=name))


class TargetReuseReport(unittest.TestCase):
    def setUp(self):
        self.name = corpus.TARGET_REUSE_NAME
        self.summary = report(self.name)

    def test_recovered_target_reuse_requires_literal_true(self):
        claim = "recoveredTargetReusedOnBothHosts"
        validate = corpus.target_reuse_fields
        self.assertIs(validate(self.summary)[claim], True)
        missing = self.summary.copy()
        del missing[claim]
        with self.assertRaisesRegex(ValueError, "invalid SDK audit corpus"):
            validate(missing)
        for value in (False, 1, "true", None):
            with self.subTest(value=value), self.assertRaisesRegex(ValueError, "invalid SDK audit corpus"):
                validate({**self.summary, claim: value})
        prior = report(corpus.TRANSACTION_HOST_NAME)
        self.assertNotIn(claim, prior)
        self.assertNotIn(claim, corpus.retained_receipt_fields(prior, expected=corpus.TRANSACTION_HOST_NAME))

    def test_retained_worker_pair_is_independent_of_live_tools(self):
        prior = report(corpus.TRANSACTION_HOST_NAME)
        other_workers = dict.fromkeys(WORKERS, "0" * 64)
        with patch.dict(corpus.REPLAY_WORKERS, other_workers), patch.dict(corpus.TRANSACTION_HOST_WORKERS, other_workers):
            corpus.retained_receipt_fields(self.summary, expected=self.name)
            corpus.retained_receipt_fields(prior, expected=corpus.TRANSACTION_HOST_NAME)
        for key in WORKERS:
            crossed = deepcopy(self.summary)
            crossed["buildSha256"][key] = other_workers[key]
            with self.subTest(worker=key), self.assertRaises(ValueError):
                corpus.retained_receipt_fields(crossed, expected=self.name)

    def test_native_audit_requires_the_exact_receipt_report(self):
        native = runpy.run_path(str(ROOT / "scripts/proofs/check-native-k7-audit.py"))
        _, profile, rows = native["subject"]()
        auditor = self.summary["buildSha256"]["receiptAuditor"]
        check = native["sdk_pairs"]
        pin = SDK["HEAD_REPORTS"][self.name]
        self.assertEqual(len(check(self.summary, auditor, profile, rows, pin=pin)), 4)
        for wrong in (None, SDK["HEAD_REPORTS"][corpus.TRANSACTION_HOST_NAME]):
            with self.subTest(pin=wrong), self.assertRaises(ValueError):
                check(self.summary, auditor, profile, rows, pin=wrong)
        for change in ({"scope": "release"}, {"releaseApproved": True}, {"releaseApproved": 0}):
            with self.subTest(change=change), self.assertRaises(ValueError):
                check({**self.summary, **change}, auditor, profile, rows, pin=pin)


class FollowupReport(unittest.TestCase):
    def setUp(self):
        self.name = corpus.FOLLOWUP_NAME
        self.summary = report(self.name)
        self.prior = report(corpus.TARGET_REUSE_NAME)

    def test_both_followup_claims_require_literal_true(self):
        validate = corpus.retained_followup_fields
        for claim in ("followupCommittedOnBothHosts", "recoveredTargetReusedOnBothHosts"):
            self.assertIs(validate(self.summary)[claim], True)
            missing = self.summary.copy()
            del missing[claim]
            with self.assertRaisesRegex(ValueError, "invalid SDK audit corpus"):
                validate(missing)
            for value in (False, 1, "true", None):
                with self.subTest(claim=claim, value=value), self.assertRaisesRegex(ValueError, "invalid SDK audit corpus"):
                    validate({**self.summary, claim: value})
        for field in ("followupCommittedOnBothHosts", "followupReceipts"):
            self.assertNotIn(field, self.prior)
            self.assertNotIn(field, corpus.retained_receipt_fields(self.prior, expected=corpus.TARGET_REUSE_NAME))

    def test_receipts_require_a_later_call_on_the_same_deployment(self):
        validate = corpus.retained_followup_fields
        checked = validate(self.summary)
        self.assertEqual(checked["publicReceipts"], self.summary["publicReceipts"])
        self.assertEqual(checked["followupReceipts"], self.summary["followupReceipts"])
        for mode in ("normal", "dropped"):
            for host, other in (("node", "browser"), ("browser", "node")):
                first = checked["publicReceipts"][mode][host]["call"]
                crossed = checked["followupReceipts"][mode][other]
                for change in (
                    crossed, first, {"transactionId": first["transactionId"]},
                    {"extrinsicHash": first["extrinsicHash"]},
                    {"height": first["finalizedHeight"]},
                    {"contractAddress": crossed["contractAddress"]},
                    {"transactionId": crossed["transactionId"]},
                    {"extrinsicHash": crossed["extrinsicHash"]},
                    {"contractStateSha256": first["contractStateSha256"]},
                    {"journal": "private sentinel"},
                ):
                    changed = deepcopy(self.summary)
                    changed["followupReceipts"][mode][host].update(change)
                    with self.subTest(mode=mode, host=host, fields=change.keys()), self.assertRaises(ValueError):
                        validate(changed)
                changed = deepcopy(self.summary)
                del changed["followupReceipts"][mode][host]
                with self.subTest(mode=mode, missing=host), self.assertRaises(ValueError):
                    validate(changed)

    def test_followup_and_target_reuse_worker_pins_are_independent_of_live_tools(self):
        other_workers = dict.fromkeys(WORKERS, "0" * 64)
        with patch.dict(corpus.REPLAY_WORKERS, other_workers), patch.dict(corpus.TRANSACTION_HOST_WORKERS, other_workers):
            corpus.retained_receipt_fields(self.summary, expected=self.name)
            corpus.retained_receipt_fields(self.prior, expected=corpus.TARGET_REUSE_NAME)
        for key in WORKERS:
            crossed = deepcopy(self.summary)
            crossed["buildSha256"][key] = other_workers[key]
            with self.subTest(worker=key), self.assertRaises(ValueError):
                corpus.retained_receipt_fields(crossed, expected=self.name)

    def test_native_audit_compares_followup_identities_and_requires_exact_pin(self):
        native = runpy.run_path(str(ROOT / "scripts/proofs/check-native-k7-audit.py"))
        raw = SDK["head_report"](self.name)
        pin = SDK["HEAD_REPORTS"][self.name]
        prior_pin = SDK["HEAD_REPORTS"][corpus.TARGET_REUSE_NAME]
        base = ROOT / "docs/development/native-k7-audit-2026-12-18.json"
        base_raw = base.read_bytes()
        audit = self.summary["buildSha256"]["receiptAuditor"]
        review = native["review"]
        native_record = json.loads(base_raw)
        with self.assertRaisesRegex(ValueError, "invalid retained K7 audit"):
            mismatched = json.dumps({**native_record, "binaries": {**native_record["binaries"], "auditor": "1" * 64}}).encode()
            review(mismatched, sha256(mismatched).hexdigest(), sdk_raw=raw, sdk_pin=pin, base_only=True)
        # Align a test fixture only. Historical native and SDK files keep their own binary identities.
        native_record["binaries"]["auditor"] = audit
        aligned = json.dumps(native_record).encode()
        result = review(aligned, sha256(aligned).hexdigest(), sdk_raw=raw, sdk_pin=pin, base_only=True)
        self.assertEqual((result["comparedDeployments"], result["comparedReceipts"]), (6, 16))
        _, profile, rows = native["subject"]()
        with self.assertRaises(ValueError):
            native["sdk_pairs"](self.summary, audit, profile, rows, pin=prior_pin)
        for field in ("transactionId", "extrinsicHash"):
            changed = json.loads(aligned)
            second = self.summary["followupReceipts"]["normal"]["browser"]
            changed["receipts"]["rust"]["call"][field] = second[field]
            crossed = json.dumps(changed).encode()
            with self.subTest(field=field), self.assertRaisesRegex(ValueError, "invalid retained K7 audit"):
                review(crossed, sha256(crossed).hexdigest(), sdk_raw=raw, sdk_pin=pin, base_only=True)


class CallHostReport(unittest.TestCase):
    def setUp(self):
        self.current = report(corpus.CALL_HOST_NAME)
        self.prior = report(corpus.FOLLOWUP_NAME)

    def test_current_and_previous_builds_each_require_their_edition(self):
        current_fields = corpus.retained_call_host_fields
        prior_fields = corpus.retained_followup_fields
        edition = corpus.EDITION
        self.assertNotEqual(self.current["buildSha256"]["archive"], self.prior["buildSha256"]["archive"])
        for summary, validate, own, other in (
            (self.current, current_fields, "CALL_HOST_RECORD", "TRANSACTION_HOST_RECORD"),
            (self.prior, prior_fields, "TRANSACTION_HOST_RECORD", "CALL_HOST_RECORD"),
        ):
            with self.subTest(edition=own):
                fields = validate(summary)
                self.assertIs(fields["followupCommittedOnBothHosts"], True)
                self.assertEqual(fields["followupReceipts"], summary["followupReceipts"])
                with patch.dict(edition, {other: edition[own]}):
                    validate(summary)
                with patch.dict(edition, {own: edition[other]}), self.assertRaises(ValueError):
                    validate(summary)
        with self.assertRaises(ValueError):
            corpus.retained_receipt_fields(self.current, expected=corpus.FOLLOWUP_NAME)
        with self.assertRaises(ValueError):
            corpus.retained_receipt_fields(self.prior, expected=corpus.CALL_HOST_NAME)

    def test_call_host_and_followup_survive_live_worker_pin_changes(self):
        other_workers = dict.fromkeys(WORKERS, "0" * 64)
        with patch.dict(corpus.REPLAY_WORKERS, other_workers), patch.dict(corpus.TRANSACTION_HOST_WORKERS, other_workers):
            corpus.retained_receipt_fields(self.current, expected=corpus.CALL_HOST_NAME)
            corpus.retained_receipt_fields(self.prior, expected=corpus.FOLLOWUP_NAME)

    def test_native_subject_stays_historical_and_sdk_pins_are_exact(self):
        native = runpy.run_path(str(ROOT / "scripts/proofs/check-native-k7-audit.py"))
        subject, pairs = native["subject"], native["sdk_pairs"]
        edition = native["EDITION"]
        with patch.dict(edition, RECORD=ROOT / "missing-current-edition", RECORD_PIN="0" * 64):
            _, profile, rows = subject()
            for summary, name, wrong_name in (
                (self.current, corpus.CALL_HOST_NAME, corpus.FOLLOWUP_NAME),
                (self.prior, corpus.FOLLOWUP_NAME, corpus.CALL_HOST_NAME),
            ):
                with self.subTest(name=name):
                    auditor = summary["buildSha256"]["receiptAuditor"]
                    result = pairs(summary, auditor, profile, deepcopy(rows), pin=SDK["HEAD_REPORTS"][name])
                    self.assertEqual(len(result), 4)
                    self.assertTrue(all(set(chain) == {"deployment", "call", "secondCall"} for chain in result))
                    for pin in (None, SDK["HEAD_REPORTS"][wrong_name]):
                        with self.assertRaises(ValueError):
                            pairs(summary, auditor, profile, deepcopy(rows), pin=pin)


class InterruptedReport(unittest.TestCase):
    def setUp(self):
        self.current = report(corpus.INTERRUPTED_NAME)
        self.prior = report(corpus.CALL_HOST_NAME)

    def test_same_archive_keeps_worker_pairs_and_applications_distinct(self):
        current = self.current["buildSha256"]
        prior = self.prior["buildSha256"]
        for key in ("archive", "installedFiles", "scalarDevelopmentEdition"):
            self.assertEqual(current[key], prior[key])
        for key in ("application", *WORKERS):
            self.assertNotEqual(current[key], prior[key])
        other = dict.fromkeys(WORKERS, "0" * 64)
        with patch.dict(corpus.REPLAY_WORKERS, other), patch.dict(corpus.TRANSACTION_HOST_WORKERS, other):
            for name, summary in ((corpus.CALL_HOST_NAME, self.prior), (corpus.INTERRUPTED_NAME, self.current)):
                self.assertEqual(corpus.retained_receipt_scenario(summary)[0], name)
        for summary, source, wrong_name in (
            (self.current, self.prior, corpus.CALL_HOST_NAME),
            (self.prior, self.current, corpus.INTERRUPTED_NAME),
        ):
            with self.assertRaises(ValueError):
                corpus.retained_receipt_fields(summary, expected=wrong_name)
            for key in ("application", *WORKERS):
                crossed = deepcopy(summary)
                crossed["buildSha256"][key] = source["buildSha256"][key]
                with self.subTest(swapped=key), self.assertRaises(ValueError):
                    corpus.retained_receipt_scenario(crossed)

    def test_native_sdk_audit_requires_exact_interrupted_pin(self):
        native = runpy.run_path(str(ROOT / "scripts/proofs/check-native-k7-audit.py"))
        _, profile, rows = native["subject"]()
        auditor = self.current["buildSha256"]["receiptAuditor"]
        pairs = native["sdk_pairs"]
        result = pairs(self.current, auditor, profile, deepcopy(rows), pin=SDK["HEAD_REPORTS"][corpus.INTERRUPTED_NAME])
        self.assertEqual(len(result), 4)
        self.assertTrue(all(set(chain) == {"deployment", "call", "secondCall"} for chain in result))
        for pin in (None, SDK["HEAD_REPORTS"][corpus.CALL_HOST_NAME]):
            with self.subTest(pin=pin), self.assertRaises(ValueError):
                pairs(self.current, auditor, profile, deepcopy(rows), pin=pin)

    def test_private_interruption_observation_stays_out_of_both_public_reports(self):
        fields = ("followupPrivateCommitInterrupted", "followupPrivateCommitInterruptedOnBothHosts")
        for summary in (self.current, self.prior):
            self.assertTrue(all(field not in summary for field in fields))
        native = runpy.run_path(str(ROOT / "scripts/proofs/check-native-k7-audit.py"))
        _, profile, rows = native["subject"]()
        auditor = self.current["buildSha256"]["receiptAuditor"]
        for field in fields:
            with self.subTest(field=field), self.assertRaises(ValueError):
                native["sdk_pairs"]({**self.current, field: True}, auditor, profile, deepcopy(rows),
                                    pin=SDK["HEAD_REPORTS"][corpus.INTERRUPTED_NAME])


class ProcessReport(unittest.TestCase):
    def setUp(self):
        self.current = report(corpus.PROCESS_NAME)
        self.prior = report(corpus.INTERRUPTED_NAME)

    def test_process_pins_are_independent_of_live_workers(self):
        changed = dict.fromkeys(WORKERS, "0" * 64)
        with patch.dict(corpus.REPLAY_WORKERS, changed), patch.dict(corpus.TRANSACTION_HOST_WORKERS, changed):
            self.assertEqual(corpus.retained_receipt_scenario(self.current)[0], corpus.PROCESS_NAME)
        with patch.object(corpus, "PROCESS_BUILD", "0" * 64), self.assertRaises(ValueError):
            corpus.retained_receipt_fields(self.current)

    def test_same_build_except_node_worker_retains_both_receipt_sets(self):
        current = self.current["buildSha256"]
        prior = self.prior["buildSha256"]
        self.assertEqual(current.keys(), prior.keys())
        self.assertEqual({key for key in current if current[key] != prior[key]}, {"nodeWorker"})
        for name, other_name, summary, source in (
            (corpus.PROCESS_NAME, corpus.INTERRUPTED_NAME, self.current, self.prior),
            (corpus.INTERRUPTED_NAME, corpus.PROCESS_NAME, self.prior, self.current),
        ):
            with self.subTest(name=name):
                self.assertEqual(corpus.retained_receipt_scenario(summary)[0], name)
                with self.assertRaises(ValueError):
                    corpus.retained_receipt_fields(summary, expected=other_name)
                crossed = deepcopy(summary)
                crossed["buildSha256"]["nodeWorker"] = source["buildSha256"]["nodeWorker"]
                with self.assertRaises(ValueError):
                    corpus.retained_receipt_fields(crossed, expected=name)

    def test_native_audit_requires_exact_process_report_pin_and_public_fields(self):
        native = runpy.run_path(str(ROOT / "scripts/proofs/check-native-k7-audit.py"))
        _, profile, rows = native["subject"]()
        auditor = self.current["buildSha256"]["receiptAuditor"]
        pairs = native["sdk_pairs"]
        pins = SDK["HEAD_REPORTS"]
        pin = pins[corpus.PROCESS_NAME]
        result = pairs(self.current, auditor, profile, deepcopy(rows), pin=pin)
        self.assertEqual(len(result), 4)
        self.assertTrue(all(set(chain) == {"deployment", "call", "secondCall"} for chain in result))
        for wrong in (None, pins[corpus.INTERRUPTED_NAME]):
            with self.subTest(pin=wrong), self.assertRaises(ValueError):
                pairs(self.current, auditor, profile, deepcopy(rows), pin=wrong)
        extra = dict(self.current, followupRecoveryProcessRestartedOnBothHosts=True)
        with self.assertRaises(ValueError):
            pairs(extra, auditor, profile, deepcopy(rows), pin=pin)


class CellReplyReport(unittest.TestCase):
    def test_reject_each_changed_build_input_before_profile_comparison(self):
        for name in SDK["K7_REPORTS"]:
            current = report(name)
            for key in current["buildSha256"]:
                changed = deepcopy(current)
                build = changed["buildSha256"]
                if key == "installedFiles":
                    build[key]["README.md"] = "0" * 64
                else:
                    build[key] = "0" * 64
                with self.subTest(name=name, key=key), self.assertRaises(ValueError):
                    corpus.retained_receipt_fields(changed, expected=name)

    def test_newly_pinned_k7_records_must_still_qualify(self):
        for name, (path, _) in SDK["K7_REPORTS"].items():
            original = json.loads(path.read_bytes())
            build = report(name)["buildSha256"]
            for field, value in (
                ("unexpectedDiagnostic", "test-only"), ("manifestSha256", "0" * 64),
                ("callbacksPerHost", 4), ("matchingTranscriptFields", 19),
                ("publicStatementFields", 21), ("duplicateVerdictKeysRejected", 1),
                ("individuallyCrossedHeadersRejected", 1), ("intentEnvelopeChangesRejectedPerHost", 3),
                ("crossedStatementRejected", 1), ("pendingCancellation", False),
                ("staleReplyRejected", False), ("publicIntents", {"node": original["publicIntents"]["node"]}),
                ("publicIntents", {**original["publicIntents"], "node": "x" * 64}),
                ("publicIntents", {**original["publicIntents"], "chrome": "0" * 63}),
                ("rustIntentSha256", original["publicIntents"]["chrome"]), ("rustIntentSha256", "x" * 64),
            ):
                raw = json.dumps({**original, field: value}).encode()
                with self.subTest(name=name, field=field, value=value), patch.dict(
                    SDK["K7_REPORTS"], {name: (path, sha256(raw).hexdigest())}
                ), self.assertRaisesRegex(ValueError, "unexpected K7|expected distinct K7"):
                    SDK["check_k7_comparison"](build, raw, name)

    def test_reject_crossed_ledger_and_offline_records(self):
        for name, other in permutations(SDK["K7_REPORTS"], 2):
            current, prior = report(name), report(other)
            corpus.retained_receipt_fields(current, expected=name)
            with self.assertRaises(ValueError):
                corpus.retained_receipt_fields(current, expected=other)
            build = current["buildSha256"]
            check = SDK["check_k7_comparison"]
            raw = SDK["K7_REPORTS"][name][0].read_bytes()
            check(build, raw, name)
            with self.assertRaisesRegex(ValueError, "unreviewed K7 proof comparison"):
                check(build, raw, other)
            with self.assertRaisesRegex(ValueError, "different K7 comparison input"):
                check(prior["buildSha256"], raw, name)
            for key in build.keys() & prior["buildSha256"].keys():
                if build[key] == prior["buildSha256"][key]:
                    continue
                crossed = deepcopy(current)
                crossed["buildSha256"][key] = prior["buildSha256"][key]
                with self.subTest(name=name, key=key), self.assertRaises(ValueError):
                    corpus.retained_receipt_fields(crossed, expected=name)


class UniqueConfigReport(unittest.TestCase):
    def setUp(self):
        self.current = report("unique-config")
        self.historical = report("terminal-node-crossed")

    def check(self, summary):
        return corpus.retained_receipt_fields(summary, expected="unique-config")

    def test_offline_k7_proofs_share_the_eight_reviewed_inputs(self):
        raw = SDK["K7_COMPARISON"].read_bytes()
        build = self.current["buildSha256"]
        check = SDK["check_k7_comparison"]
        check(build, raw)
        evidence = json.loads(raw)
        self.assertEqual(set(evidence["publicIntents"]), {"node", "chrome"})
        self.assertEqual(len({*evidence["publicIntents"].values(), evidence["rustIntentSha256"]}), 3)
        self.assertEqual(evidence["matchingTranscriptFields"], 20)
        self.assertEqual(evidence["publicStatementFields"], 22)
        self.assertIs(evidence["crossedStatementRejected"], True)
        for key in ("archive", "application", "binding", "fixture", "nativeRuntime",
                    "nodeAddon", "wasm", "proofParameters"):
            with self.subTest(key=key), self.assertRaisesRegex(ValueError, "different K7 comparison input"):
                check(dict(build, **{key: "0" * 64}), raw)
        with self.assertRaisesRegex(ValueError, "unreviewed K7 proof comparison"):
            check(build, raw + b" ")
        with self.assertRaisesRegex(ValueError, "different K7 comparison input"):
            check(self.historical["buildSha256"], raw)

    def test_retained_record_survives_a_new_live_edition(self):
        with patch.dict(corpus.EDITION, RECORD=corpus.EDITION["READ_GUARD_RECORD"],
                        RECORD_PIN=corpus.EDITION["READ_GUARD_RECORD_PIN"]):
            self.check(self.current)
            with self.assertRaises(ValueError):
                corpus.audit_fields(self.current, bootstrap=True, current_edition=True)

    def test_selected_current_report_rejects_crossed_provenance(self):
        self.assertEqual(self.check(self.current)["publicReceipts"], self.current["publicReceipts"])
        self.assertEqual(self.current["buildSha256"]["scalarDevelopmentEdition"], corpus.EDITION["UNIQUE_CONFIG_RECORD_PIN"])

        for label, changes in (
            ("preceding edition", {"scalarDevelopmentEdition": self.historical["buildSha256"]["scalarDevelopmentEdition"]}),
            ("historical archive", {"archive": self.historical["buildSha256"]["archive"]}),
            ("foreign native runtime", {"nativeRuntime": sha256(b"different runtime").hexdigest()}),
        ):
            with self.subTest(label=label), self.assertRaises(ValueError):
                crossed = deepcopy(self.current)
                crossed["buildSha256"].update(changes)
                self.check(crossed)

        crossed = deepcopy(self.current)
        crossed["buildSha256"]["installedFiles"]["README.md"] = sha256(b"different installed member").hexdigest()
        # An otherwise valid member map still has the wrong reviewed identity.
        corpus._audit_fields(crossed, bootstrap=True, edition="UNIQUE_CONFIG_")
        with self.assertRaises(ValueError):
            self.check(crossed)

        corpus.retained_receipt_fields(self.historical, expected="terminal-node-crossed")
        with self.assertRaises(ValueError):
            self.check(self.historical)
        with self.assertRaisesRegex(ValueError, "unreviewed SDK qualification"):
            SDK["check_qualification"](Path("unused-for-pin-check"), SDK["head_report"]("terminal-node-crossed"),
                                       "unique-config")

    def test_selected_current_report_requires_exact_terminal_and_conflict_claims(self):
        for field in (
            corpus.TERMINAL_LOSS_CLAIM,
            "staleJournalRevisionRejectedOnBothHosts",
            "stalePrivateRevisionRejectedOnBothHosts",
        ):
            self.assertIs(self.check(self.current)[field], True)
            without = self.current.copy()
            del without[field]
            with self.subTest(field=field, missing=True), self.assertRaises(ValueError):
                self.check(without)
            for invalid in (False, 1, "true"):
                with self.subTest(field=field, value=invalid), self.assertRaises(ValueError):
                    self.check({**self.current, field: invalid})


if __name__ == "__main__":
    unittest.main()
