"""Exercise the shareable projection against a freshly checked operation."""
import hashlib
import json
import re
import runpy
import subprocess
import tempfile
from pathlib import Path
import sys
import unittest
from unittest.mock import patch

import replay_corpus as corpus
import replay_evidence
from replay_evidence import PROFILE, STATE, check_live_host, check_node_interruption, evidence, shared_graph
from replay_host import journal_passed, replay
import synthetic_run as synthetic

REFUSALS = ("signingRefused", "crossedIdRefused", "noRecordRefused", "staleStateRefused",
            "changedParametersRefused")


class HostDiagnostics(unittest.TestCase):
    def test_native_output_stays_private(self):
        # Capture the runner at the OS boundary. Python stream redirection
        # alone would miss inherited file descriptors in a native provider.
        runner = """
import sys
from replay_host import replay
options = {"NOCTIUM_ACK_MODE": "lost"} if sys.argv[1] == "node" else {}
print(replay([sys.executable, "-c", sys.argv[2]], **options)["passed"])
"""
        sentinel = "private-native-sentinel"
        failure_record = {"passed": False, "workerRestarted": False, "error": "browser_witness_failed"}
        witness_failure = json.dumps(failure_record, indent=2)
        unsafe_browser_stdout = {
            "non-object": json.dumps([failure_record]),
            "nested record": json.dumps({"result": failure_record}),
            "missing field": json.dumps({"passed": False, "error": "browser_witness_failed"}),
            "extra field": json.dumps(dict(failure_record, details=sentinel)),
            "numeric passed": json.dumps(dict(failure_record, passed=0)),
            "passed true": json.dumps(dict(failure_record, passed=True)),
            "numeric restart": json.dumps(dict(failure_record, workerRestarted=0)),
            "string restart": json.dumps(dict(failure_record, workerRestarted="false")),
            "nested error": json.dumps(dict(failure_record, error={"message": sentinel})),
            "unknown stage": json.dumps(dict(failure_record, error=f"browser_{sentinel}_failed")),
            "wrong host": json.dumps(dict(failure_record, error="node_witness_failed")),
            "trailing stage text": json.dumps(dict(failure_record, error=f"browser_witness_failed {sentinel}")),
            "duplicate field": witness_failure.replace('"passed": false', '"passed": true, "passed": false'),
            "trailing output": witness_failure + "\n" + sentinel,
            "invalid encoding": b"\xff" + sentinel.encode(),
            "excessive nesting": "[" * 10000 + witness_failure + "]" * 10000,
        }
        cases = [
            ("node", '{"passed":true}', sentinel, 0, None),
            ("browser", sentinel, sentinel, 0, "replay unavailable or malformed"),
            ("node", '{"passed":false,"passed":true}', sentinel, 0, "replay unavailable or malformed"),
            ("browser", '{"passed":true,"call":{"height":"1","height":"2"}}', sentinel, 0,
             "replay unavailable or malformed"),
            ("node", sentinel, "node_signing_failed", 1, "signing failed"),
            ("node", sentinel, "node_crossed_id_failed", 1, "crossed_id failed"),
            ("node", sentinel, "node_no_record_failed", 1, "no_record failed"),
            ("node", sentinel, "node_stale_state_failed", 1, "stale_state failed"),
            ("node", sentinel, "node_changed_parameters_failed", 1, "changed_parameters failed"),
            ("browser", sentinel, "browser_retry_failed", 1, "retry failed"),
            ("browser", json.dumps(dict(failure_record, error="browser_crossed_id_failed")), sentinel, 1,
             "crossed_id failed"),
            ("browser", json.dumps(dict(failure_record, error="browser_no_record_failed")), sentinel, 1,
             "no_record failed"),
            ("browser", json.dumps(dict(failure_record, error="browser_stale_state_failed")), sentinel, 1,
             "stale_state failed"),
            ("browser", json.dumps(dict(failure_record, error="browser_changed_parameters_failed")), sentinel, 1,
             "changed_parameters failed"),
            ("node", sentinel, "node_retry_failed\n" + sentinel, 1, "worker failed"),
            ("node", sentinel, "node_recovery_failed\ncause: SdkError uncertain at native.mjs:1:2, recover.js:3:4\n",
             1, "recovery failed: SdkError uncertain at native.mjs:1:2, recover.js:3:4"),
            ("node", sentinel, "node_recovery_failed\ncause: PublicMismatch finalized_state_bytes expected 1482 got 1486",
             1, "recovery failed: PublicMismatch finalized_state_bytes expected 1482 got 1486"),
            ("node", sentinel, "node_recovery_failed\ncause: Error " + sentinel, 1, "worker failed"),
            ("node", sentinel, "node_recovery_failed\ncause: Error at native.mjs:1:2 " + sentinel, 1, "worker failed"),
            ("browser", sentinel, sentinel, 1, "worker failed"),
            ("browser", sentinel, "node_witness_failed", 1, "worker failed"),
            ("node", witness_failure, sentinel, 1, "worker failed"),
            ("browser", witness_failure, sentinel, 0, None),
            ("browser", witness_failure, sentinel, 1, "witness failed"),
            ("browser", json.dumps(dict(failure_record, error="browser_preflight_failed")), sentinel, 1,
             "preflight failed"),
            ("browser", json.dumps(dict(failure_record, error="browser_finality_failed", workerRestarted=True)),
             sentinel, 1, "finality failed"),
        ]
        cases = [(f"worker exit {index}", *case) for index, case in enumerate(cases)]
        cases.extend((label, "browser", stdout, sentinel, 1, "worker failed")
                     for label, stdout in unsafe_browser_stdout.items())
        for label, host, stdout, stderr, code, failure in cases:
            with self.subTest(case=label, host=host, failure=failure):
                stdout_bytes = stdout.encode() if isinstance(stdout, str) else stdout
                provider = (f"import os; os.write(1, {stdout_bytes!r}); "
                            f"os.write(2, {stderr.encode()!r}); raise SystemExit({code})")
                result = subprocess.run([sys.executable, "-B", "-c", runner, host, provider],
                                        cwd=Path(__file__).resolve().parent,
                                        capture_output=True, timeout=15)
                self.assertNotIn(sentinel.encode(), result.stdout + result.stderr)
                if failure is None:
                    expected = f"{json.loads(stdout)['passed']}\n".encode()
                    self.assertEqual((result.returncode, result.stdout, result.stderr), (0, expected, b""))
                else:
                    self.assertEqual((result.returncode, result.stdout), (1, b""))
                    self.assertEqual(result.stderr.splitlines()[-1], f"RuntimeError: {host} {failure}".encode())


    def test_browser_parse_recursion_stays_private(self):
        failed = subprocess.CalledProcessError(1, ["browser"], output=b"[]", stderr=b"private-stderr")
        with (patch("replay_host.subprocess.run", side_effect=failed),
              patch("replay_host.json.loads", side_effect=RecursionError("private-parse-error")),
              self.assertRaisesRegex(RuntimeError, "^browser worker failed$") as error):
            replay(["browser"])
        self.assertTrue(error.exception.__suppress_context__)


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


class Projection(unittest.TestCase):
    def setUp(self):
        op = json.loads(raw)
        self.node = {
            "stagedWitnessRefused": True, "stagedWitnessCancelled": True, "recoveredTargetReused": True, "followupCommitted": True,
            **dict.fromkeys(REFUSALS, True),
            "crossedApprovalsRefused": True, "preparedCancellationDurable": True,
            "preparedProgressInterrupted": True, "committedProgressInterrupted": True,
            "lostPrivateCommitAcknowledgementRecovered": False, "followupPrivateCommitInterrupted": False,
            "stalePrivateRevisionRejected": False, "staleJournalRevisionRejected": False,
            "lostInitialPersistAcknowledgementRecovered": False,
            "fixture": {"manifestSha256": op["manifestSha256"]}, "profile": PROFILE,
            "finalizedStateSha256": STATE, "lostSubmissionAcknowledgementRecovered": False,
            "privateCommitted": True, "recoveredInFreshProcess": True,
            "privateRevisionAfterCommit": "r2", "acknowledgedHead": "7",
            "callReceipt": {"height": "7", "finalizedHeight": "9", "contractStateSha256": STATE},
            "retryCommit": {"privateRevision": "r2", "privateCommitted": True, "phase": "Committed"},
        }
        self.browser = {
            "stagedWitnessRefused": True, "stagedWitnessCancelled": True, "recoveredTargetReused": True, "followupCommitted": True,
            **dict.fromkeys(REFUSALS, True),
            "crossedApprovalsRefused": True, "preparedCancellationDurable": True,
            "preparedProgressInterrupted": True, "committedProgressInterrupted": True,
            "lostPrivateCommitAcknowledgementRecovered": False, "followupPrivateCommitInterrupted": False,
            "stalePrivateRevisionRejected": False, "staleJournalRevisionRejected": False,
            "lostInitialPersistAcknowledgementRecovered": False,
            "manifestSha256": op["manifestSha256"], "planSha256": op["planSha256"],
            "passed": True, "workerRestarted": True, "dropAck": False, "staleRejected": False,
            "recovered": True, "privateCommits": 1, "digest": STATE,
            "acknowledgedHead": "8", "observedHead": "10", "finalizedHeight": "8",
        }

    def mismatch(self, name, field):
        return self.assertRaisesRegex(ValueError, f"^{name} recovery or finality mismatch: {re.escape(field)}$")

    def missing(self, name, field):
        return self.assertRaisesRegex(ValueError, f"^malformed host recovery report: {name} missing {field}$")

    def project(self, profile=None):
        return evidence(raw if profile is None else profile, self.node, self.browser, False)

    def test_worker_checks_before_chain_audit(self):
        root = Path(__file__).resolve().parents[3]
        validate = runpy.run_path(str(root / "scripts/proofs/check-sdk-scalar-finality.py"))["validate"]
        record = synthetic.summary()
        pins = record["buildSha256"]
        for name, host in (("node", self.node), ("browser", self.browser)):
            pair = record["publicReceipts"]["normal"][name]
            included, ack, tip = record["finalizedHeads"]["normal"][name]
            host.update(finality=pair, acknowledgedHead=ack)
            if name == "node":
                host.update(callReceipt=dict(pair["call"]), deploymentReceipt=dict(pair["deployment"]))
                host["fixture"].update(addonSha256=pins["nodeAddon"], runtimeSha256=pins["nativeRuntime"],
                                       srsSha256=pins["proofParameters"])
                host.update(contractAddress=pair["call"]["contractAddress"],
                            providerCalls=["cache", "cache", "lookup", "cache", "lookup"],
                            alteredArtifactRejected={"status": 1, "message": "artifact_mismatch"})
                changes = [(host, "providerCalls", host["providerCalls"][:-1]),
                           (host, "contractAddress", "wrong"),
                           (host["alteredArtifactRejected"], "status", True),
                           (host["alteredArtifactRejected"], "message", "unexpected"),
                           (host["fixture"], "srsSha256", "wrong"),
                           (host["fixture"], "addonSha256", "wrong"),
                           (host["fixture"], "runtimeSha256", "wrong"),
                           (host["callReceipt"], "extrinsicIndex", float(pair["call"]["extrinsicIndex"])),
                           (host["deploymentReceipt"], "transactionId", pair["call"]["transactionId"]),
                           (host["retryCommit"], "privateRevision", "r3")]
            else:
                host.update(finalizedHeight=included, observedHead=tip)
                changes = [(host, "finalizedHeight", str(int(included) - 1)),
                           (host, "observedHead", str(int(tip) + 1)), (host, "privateCommits", True)]
            self.assertEqual(check_live_host(raw, name, host, False, pins, validate), pair)
            for obj, key, value in changes + [(host, "finality", {}), (host, "committedProgressInterrupted", 1),
                                                (host, "stagedWitnessCancelled", 1), (host, "recoveredTargetReused", 1)]:
                with self.subTest(host=name, field=key):
                    saved, obj[key] = obj[key], value
                    if key == "finality":
                        refusal = self.assertRaisesRegex(ValueError, f"^malformed {name} finality report$")
                    elif key == "privateRevision":
                        refusal = self.mismatch(name, "retryCommit.privateRevision")
                    elif key in ("privateCommits", "committedProgressInterrupted", "stagedWitnessCancelled",
                                 "recoveredTargetReused"):
                        refusal = self.mismatch(name, key)
                    else:
                        refusal = self.assertRaisesRegex(ValueError, f"^inconsistent {name} receipt or build projection: {key}$")
                    with refusal:
                        check_live_host(raw, name, host, False, pins, validate)
                    obj[key] = saved

    def test_complete_shared_graph(self):
        with tempfile.TemporaryDirectory() as temp:
            work = Path(temp)
            (work / "web").mkdir()
            manifest = work / "shared-outputs.json"
            pins = {}
            chunk = "web/chunk-01234567.js"
            for name in ("web/app.js", "web/recover.js", "web/TypedWitness.ScalarWitness.claim.js", chunk):
                (work / name).write_text(name)
                pins[name] = hashlib.sha256(name.encode()).hexdigest()
            manifest.write_text(json.dumps(pins))
            self.assertEqual(shared_graph(work), pins)
            (work / chunk).write_text("changed")
            with self.assertRaisesRegex(ValueError, "after bundling"):
                shared_graph(work)
            del pins[chunk]
            manifest.write_text(json.dumps(pins))
            with self.assertRaisesRegex(ValueError, "shared client graph"):
                shared_graph(work)

    def test_hidden_fields(self):
        expected = self.project()
        self.node["callReceipt"]["private"] = "private-marker"
        self.node["fixture"]["wallet"] = "private-marker"
        self.browser["journal"] = {"key": "private-marker"}
        self.assertEqual(self.project(), expected)
        self.assertNotIn("private-marker", json.dumps(self.project()))
        self.assertEqual(set(expected), {
            "operationProfile", "profile", "manifestSha256", "nodeFinalizedHeight",
            "browserFinalizedHeight", "contractStateSha256", "recovered",
            "privateCommitsPerCall", "droppedAcknowledgement",
        })
        self.assertNotIn("journal", expected)
        self.assertNotIn("wallet", expected)

    def test_staged_witness_refusal_required_on_both_hosts(self):
        self.project()
        for name, host in (("node", self.node), ("browser", self.browser)):
            original = host.pop("stagedWitnessRefused")
            with self.missing(name, "stagedWitnessRefused"):
                self.project()
            for bad in (False, 0, "true", None, {}):
                host["stagedWitnessRefused"] = bad
                with self.subTest(value=bad), self.mismatch(name, "stagedWitnessRefused"):
                    self.project()
            host["stagedWitnessRefused"] = original

    def test_staged_cancellation_and_reuse_required_on_each_host_in_both_scenarios(self):
        for drop in (False, True):
            if drop:
                self.dropped()
            evidence(raw, self.node, self.browser, drop)
            for name, host in (("node", self.node), ("browser", self.browser)):
                for key in ("stagedWitnessCancelled", "recoveredTargetReused", "followupCommitted", *REFUSALS):
                    with self.subTest(drop=drop, host=name, missing=key):
                        host.pop(key)
                        with self.missing(name, key):
                            evidence(raw, self.node, self.browser, drop)
                    for bad in (False, 1, "true", None):
                        with self.subTest(drop=drop, host=name, field=key, value=bad):
                            host[key] = bad
                            with self.mismatch(name, key):
                                evidence(raw, self.node, self.browser, drop)
                    host[key] = True

    def test_modified_profile(self):
        self.project()
        for field in ("scope", "operation", "excludedOperations", "private", "registrySha256",
                      "declaration", "entrypointIndex", "sourceSha256", "targetSha256"):
            with self.subTest(field=field), self.assertRaisesRegex(ValueError, "unexpected development"):
                self.project(json.dumps({**json.loads(raw), field: "private-marker"},
                                        separators=(",", ":")).encode())

    def test_heights(self):
        self.project()
        for host in (self.node["callReceipt"], self.browser):
            original = host["finalizedHeight"]
            for bad in ("private-marker", 7, "0", "01", "1\n", "２", str(2**64), {"key": "value"}):
                host["finalizedHeight"] = bad
                with self.subTest(value=bad), self.assertRaisesRegex(ValueError, "^invalid finalized height$"):
                    self.project()
            host["finalizedHeight"] = original

    def test_approval_controls(self):
        self.project()
        for name, host in (("node", self.node), ("browser", self.browser)):
            for key in ("crossedApprovalsRefused", "preparedCancellationDurable",
                        "preparedProgressInterrupted", "committedProgressInterrupted"):
                host.pop(key)
                refusal = self.missing(name, key) if key == "committedProgressInterrupted" else self.mismatch(name, key)
                with refusal:
                    self.project()
                for bad in (False, 1, "true", None):
                    host[key] = bad
                    with self.mismatch(name, key):
                        self.project()
                host[key] = True

    def test_normal_run_does_not_claim_a_delayed_write(self):
        self.project()
        for name, host in (("node", self.node), ("browser", self.browser)):
            for bad in (True, 0, "false", None):
                host["staleJournalRevisionRejected"] = bad
                with self.mismatch(name, "staleJournalRevisionRejected"):
                    self.project()
            host["staleJournalRevisionRejected"] = False

    def test_node_termination_requires_the_requested_interruption(self):
        key = "followupRecoveryProcessKilled"
        for drop in (False, True):
            check_node_interruption(self.node, drop, "0")
        check_node_interruption(self.node, False, "1")
        self.dropped()
        killed = {**self.node, key: True}
        check_node_interruption(killed, True, "1")
        with self.assertRaisesRegex(ValueError, "^missing Node process termination$"):
            check_node_interruption(self.node, True, "1")
        for bad in (False, 1, "true", None):
            with self.assertRaisesRegex(ValueError, "^missing Node process termination$"):
                check_node_interruption({**self.node, key: bad}, True, "1")
        for drop, mode in ((False, "0"), (False, "1"), (True, "0"), (True, "yes")):
            reason = "invalid Node interruption mode" if mode == "yes" else "unexpected Node process termination"
            with self.assertRaisesRegex(ValueError, f"^{reason}$"):
                check_node_interruption(killed, drop, mode)
        with self.assertRaisesRegex(ValueError, "^missing Node process termination$"):
            check_node_interruption({**killed, "followupPrivateCommitInterrupted": False}, True, "1")

    def test_followup_interruption_is_bound_to_the_dropped_scenario(self):
        key = "followupPrivateCommitInterrupted"
        for drop in (False, True):
            if drop:
                self.dropped()
            evidence(raw, self.node, self.browser, drop)
            for name, host in (("node", self.node), ("browser", self.browser)):
                host.pop(key)
                with self.subTest(drop=drop, host=name, missing=key), self.missing(name, key):
                    evidence(raw, self.node, self.browser, drop)
                for bad in (not drop, int(drop), str(drop), None):
                    host[key] = bad
                    with self.subTest(drop=drop, host=name, bad=bad), self.mismatch(name, key):
                        evidence(raw, self.node, self.browser, drop)
                host[key] = drop

    def dropped(self):
        for host in (self.node, self.browser):
            del host["crossedApprovalsRefused"], host["preparedCancellationDurable"], host["preparedProgressInterrupted"]
            host["lostInitialPersistAcknowledgementRecovered"] = True
            host["lostPrivateCommitAcknowledgementRecovered"] = True
            host["followupPrivateCommitInterrupted"] = True
            host["staleJournalRevisionRejected"] = True
        self.node.update(acknowledgedHead=None, lostSubmissionAcknowledgementRecovered=True, stalePrivateRevisionRejected=True)
        self.browser.update(acknowledgedHead=None, dropAck=True, staleRejected=True, stalePrivateRevisionRejected=True)

    def test_terminal_recovery_requires_two_reviewed_workers_and_both_retries(self):
        pins = dict(corpus.REPLAY_WORKERS)
        result, normal = corpus.live_scenario(raw, self.node, self.browser, False, pins)
        self.assertEqual(result, self.project())
        self.assertNotIn(corpus.TERMINAL_LOSS_CLAIM, normal)
        self.dropped()
        _, dropped = corpus.live_scenario(raw, self.node, self.browser, True, pins)
        self.assertIs(dropped[corpus.TERMINAL_LOSS_CLAIM], True)
        reuse_claim = "recoveredTargetReusedOnBothHosts"
        self.assertIs(normal[reuse_claim], True)
        self.assertIs(dropped[reuse_claim], True)
        followup_claim = "followupCommittedOnBothHosts"
        self.assertIs(normal[followup_claim], True)
        self.assertIs(dropped[followup_claim], True)
        refusals = {key + "OnBothHosts": True for key in REFUSALS}
        self.assertEqual(normal.keys() & dropped.keys(), {reuse_claim, followup_claim, *refusals})
        controls = runpy.run_path(str(Path(__file__).with_name("check-scalar-profile.py")))["CONTROLS"]
        self.assertEqual(normal | dropped, {control + "OnBothHosts": True for control in controls})
        for name, host in (("node", self.node), ("browser", self.browser)):
            with self.subTest(dropped="staged refusal"), self.mismatch(name, "stagedWitnessRefused"):
                host["stagedWitnessRefused"] = False
                corpus.live_scenario(raw, self.node, self.browser, True, pins)
            host["stagedWitnessRefused"] = True
        with self.assertRaisesRegex(ValueError, "unexpected SDK replay worker"):
            corpus.verify_terminal_workers({**pins, "nodeRunner": "0" * 64})
        for key in corpus.TERMINAL_WORKERS:
            changed = {**pins, key: "1" * 64}
            with self.subTest(worker=key), patch.dict(corpus.REPLAY_WORKERS, changed):
                corpus.verify_replay_workers(changed)
                with self.assertRaisesRegex(ValueError, "unreviewed SDK terminal"):
                    corpus.verify_terminal_workers(changed)
                with self.assertRaisesRegex(ValueError, "unreviewed SDK terminal"):
                    corpus.live_scenario(raw, self.node, self.browser, True, changed)
        for name, host in (("node", self.node), ("browser", self.browser)):
            key = "lostPrivateCommitAcknowledgementRecovered"
            del host[key]
            with self.missing(name, key):
                corpus.live_scenario(raw, self.node, self.browser, True, pins)
            host[key] = True

    def test_stale_revision_on_both_hosts(self):
        self.dropped()
        evidence(raw, self.node, self.browser, True)
        for name, host in (("node", self.node), ("browser", self.browser)):
            host["preparedProgressInterrupted"] = True
            with self.mismatch(name, "preparedProgressInterrupted"):
                evidence(raw, self.node, self.browser, True)
            del host["preparedProgressInterrupted"]
            for bad in (False, 1, "true", None):
                host["committedProgressInterrupted"] = bad
                with self.mismatch(name, "committedProgressInterrupted"):
                    evidence(raw, self.node, self.browser, True)
            host["committedProgressInterrupted"] = True
            for bad in (False, 1, "true", None):
                host["stalePrivateRevisionRejected"] = bad
                with self.mismatch(name, "stalePrivateRevisionRejected"):
                    evidence(raw, self.node, self.browser, True)
            host["stalePrivateRevisionRejected"] = True
            del host["staleJournalRevisionRejected"]
            with self.missing(name, "staleJournalRevisionRejected"):
                evidence(raw, self.node, self.browser, True)
            for bad in (False, 1, "true", None):
                host["staleJournalRevisionRejected"] = bad
                with self.mismatch(name, "staleJournalRevisionRejected"):
                    evidence(raw, self.node, self.browser, True)
            host["staleJournalRevisionRejected"] = True
            for bad in (False, 1, "true", None):
                host["lostInitialPersistAcknowledgementRecovered"] = bad
                with self.mismatch(name, "lostInitialPersistAcknowledgementRecovered"):
                    evidence(raw, self.node, self.browser, True)
            host["lostInitialPersistAcknowledgementRecovered"] = True

            for bad in (False, 1, "true", None):
                host["lostPrivateCommitAcknowledgementRecovered"] = bad
                with self.mismatch(name, "lostPrivateCommitAcknowledgementRecovered"):
                    evidence(raw, self.node, self.browser, True)
            host["lostPrivateCommitAcknowledgementRecovered"] = True

    def test_incomplete_or_crossed(self):
        self.project()
        for obj, field, bad in (
            (self.node["callReceipt"], "height", "8"),
            (self.node["callReceipt"], "finalizedHeight", "7"),
            (self.browser, "observedHead", "8"),
            (self.browser, "acknowledgedHead", "7"),
            (self.node["callReceipt"], "contractStateSha256", "wrong"),
            (self.node, "privateCommitted", "false"),
            (self.node, "lostSubmissionAcknowledgementRecovered", 0),
            (self.node["retryCommit"], "privateCommitted", False),
            (self.node["retryCommit"], "privateRevision", "r3"),
            (self.node["fixture"], "manifestSha256", "wrong"),
            (self.browser, "planSha256", "wrong"),
            (self.browser, "workerRestarted", 1),
            (self.browser, "privateCommits", True),
            (self.browser, "privateCommits", 2),
            (self.browser, "digest", "wrong"),
        ):
            name = "browser" if obj is self.browser else "node"
            if field in ("height", "finalizedHeight", "observedHead", "acknowledgedHead"):
                reason = "finalized heads"
            elif obj is self.node["retryCommit"]:
                reason = "retryCommit." + field
            else:
                reason = field
            original = obj[field]
            obj[field] = bad
            with self.subTest(field=field), self.mismatch(name, reason):
                self.project()
            obj[field] = original
        del self.node["retryCommit"]
        with self.missing("node", "retryCommit"):
            self.project()


if __name__ == "__main__":
    if len(sys.argv) > 1:
        raw = Path(sys.argv.pop(1)).read_bytes()
    else:
        raw = synthetic.operation_raw()
        replay_evidence.OPERATION_SHA256 = hashlib.sha256(raw).hexdigest()
    unittest.main()
