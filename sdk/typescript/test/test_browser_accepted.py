"""Checks for Chrome interruption at the second accepted call."""
from copy import deepcopy
from pathlib import Path
import runpy
import tempfile
import unittest
from unittest.mock import Mock, patch

import accepted_process_server as server
import replay_browser_accepted as audit
from replay_evidence import REFUSALS, STATE
import synthetic_run as synthetic
from test_browser_process_server import SUBMIT, OBSERVE, request, sent, digest

PARAMETERS, SNAPSHOT = "chain.parameters.v1", "chain.snapshot.v1"
RUNS = runpy.run_path(str(audit.worker.ROOT / "tests/synthetic_scalar_runs.py"))
FIRST_CLAIMS = (
    "passed", "committedProgressInterrupted", "stagedWitnessCancelled", "stagedWitnessRefused", "signingRefused",
    "recovered", "recoveredTargetReused", "staleRejected", "stalePrivateRevisionRejected",
    "staleJournalRevisionRejected", "lostInitialPersistAcknowledgementRecovered",
    "lostPrivateCommitAcknowledgementRecovered", "dropAck")
BUILD = {"buildSha256": {"archive": "a" * 64}, "toolVersions": {"chrome": "1.2.3.4"}}


def observed(n):
    return {"kind": "observed", "status": "finalized", "receipt": {
        "event": "Call" if n else "Deploy", "transactionId": digest(n), "contractAddress": "1" * 64,
        "height": n + 4, "blockHash": "2" * 64, "finalizedHeight": n + 4, "finalizedHash": "2" * 64,
        "extrinsicHash": "3" * 64, "extrinsicIndex": 0, "contractState": [n],
    }}


def schedule(reason):
    return f"^invalid browser process schedule: {reason}$"


class AcceptedScheduleTests(unittest.TestCase):
    def setUp(self):
        self.trace = server.AcceptedSchedule()
        for n in range(3):
            sent(self.trace, n)
            self.trace.response(OBSERVE, digest(n), observed(n))
        deploy, first, second = self.trace.before
        self.marker = {"stage": "durableAccepted", "first": {"finality": {"deployment": deploy, "call": first}},
                       "second": second}
        self.result = {"passed": True, "writerLockAvailableOnRestart": True, "observed": deepcopy(second),
                       "refusals": dict.fromkeys(server.RECOVERY_REFUSALS, True)}

    def restart(self):
        self.trace.result(self.marker)
        self.trace.results.get_nowait()
        self.trace.transition()

    def observe(self, n):
        self.trace.response(OBSERVE, self.trace.request(request(OBSERVE, n)), observed(n))

    def refuse_calls(self, count=3):
        """Send what the recovery worker sends for its refused calls."""
        self.trace.request({"operation": PARAMETERS})
        for _ in range(count):
            self.observe(1)
            self.trace.request({"operation": SNAPSHOT})

    def test_the_refused_calls_follow_in_their_exact_order(self):
        self.restart()
        for early in ({"operation": PARAMETERS}, {"operation": SNAPSHOT}, request(OBSERVE, 1)):
            with (
                self.subTest(early=early),
                self.assertRaisesRegex(ValueError, schedule("recovery transaction" if early["operation"] == OBSERVE else "recovery operation")),
            ):
                self.trace.request(early)
        self.observe(2)
        self.observe(2)
        for wrong in ({"operation": SNAPSHOT}, request(OBSERVE, 1), request(OBSERVE, 2), request(SUBMIT, 3)):
            with (
                self.subTest(wrong=wrong),
                self.assertRaisesRegex(ValueError, schedule("recovery operation")),
            ):
                self.trace.request(wrong)
        self.trace.request({"operation": PARAMETERS})
        for wrong in ({"operation": PARAMETERS}, {"operation": SNAPSHOT}, request(OBSERVE, 2)):
            with (
                self.subTest(wrong=wrong),
                self.assertRaisesRegex(ValueError, schedule("recovery transaction" if wrong["operation"] == OBSERVE else "recovery operation")),
            ):
                self.trace.request(wrong)
        self.trace.response(OBSERVE, self.trace.request(request(OBSERVE, 1)), {"kind": "observed", "status": "pending"})
        self.observe(1)
        for funded in ("funding.native.v1", "approval.sign.v1", SUBMIT, OBSERVE):
            with (
                self.subTest(funded=funded),
                self.assertRaisesRegex(ValueError, schedule("recovery operation")),
            ):
                self.trace.request(request(funded, 1))

    def test_a_skipped_or_repeated_refused_call_is_no_result(self):
        self.restart()
        self.observe(2)
        self.observe(2)
        self.refuse_calls(2)
        with self.assertRaisesRegex(ValueError, schedule("missing refused calls")):
            self.trace.result(self.result)
        self.observe(1)
        self.trace.request({"operation": SNAPSHOT})
        for wrong in (request(OBSERVE, 1), {"operation": SNAPSHOT}, {"operation": PARAMETERS}):
            with (
                self.subTest(wrong=wrong),
                self.assertRaisesRegex(ValueError, schedule("unexpected recovery request")),
            ):
                self.trace.request(wrong)
        for refusals in ({}, {**self.result["refusals"], "other": True},
                         *({**self.result["refusals"], name: 1} for name in server.RECOVERY_REFUSALS)):
            with (
                self.subTest(refusals=refusals),
                self.assertRaisesRegex(ValueError, schedule("refusal fields" if refusals.keys() != self.result["refusals"].keys() else "refusal result")),
            ):
                self.trace.result({**self.result, "refusals": refusals})
        self.trace.result(self.result)

    def test_only_fresh_observations_of_second_call(self):
        self.restart()
        for op, n in ((SUBMIT, 3), ("approval.sign.v1", 2), ("funding.native.v1", 2), (OBSERVE, 1)):
            with (
                self.subTest(op=op),
                self.assertRaisesRegex(ValueError, schedule("recovery transaction" if op == OBSERVE else "recovery operation")),
            ):
                self.trace.request(request(op, n))
        for _ in range(2):
            with self.assertRaisesRegex(ValueError, schedule("observation count")):
                self.trace.result(self.result)
            self.observe(2)
        self.refuse_calls()
        with self.assertRaisesRegex(ValueError, schedule("first observation")):
            self.trace.result({**self.result, "observed": self.trace.before[0]})
        with self.assertRaisesRegex(ValueError, schedule("writer lock")):
            self.trace.result({**self.result, "writerLockAvailableOnRestart": 1})
        self.trace.result(self.result)

    def test_incomplete_or_crossed_marker(self):
        for replacement, reason in zip([{"stage": "durableUncertain"}, {"second": self.trace.before[1]},
                            {"attemptId": "private"}, {"second": {**self.marker["second"], "height": "11"}}],
                                       ("marker stage", "marker transactions", "marker fields", "marker observations"), strict=True):
            with (
                self.subTest(keys=list(replacement)),
                self.assertRaisesRegex(ValueError, schedule(reason)),
            ):
                self.trace.result({**self.marker, **replacement})
        with self.assertRaisesRegex(ValueError, schedule("submission count")):
            sent(self.trace, 3)
        pending = server.AcceptedSchedule()
        sent(pending, 0)
        with self.assertRaisesRegex(ValueError, schedule("pending submission")):
            sent(pending, 1)

    def test_recovery_must_distinguish_reload(self):
        self.restart()
        self.trace.response(OBSERVE, digest(2), observed(2))
        later = observed(2)
        later["receipt"].update(finalizedHeight=9, finalizedHash="9" * 64)
        self.trace.response(OBSERVE, digest(2), later)
        self.refuse_calls()
        with self.assertRaisesRegex(ValueError, schedule("first observation")):
            self.trace.result({**self.result, "observed": self.trace.after[-1]})
        self.trace.result(self.result)

    def test_kill_then_wait_before_launch(self):
        events = []
        writer = Mock(pid=10)
        writer.kill.side_effect = lambda: events.append("kill")
        writer.wait.side_effect = lambda **kw: events.append("reap") or -9
        recovery = Mock(pid=11)

        def launch(*args):
            events.append(args[-2])
            return writer if args[-2] == "write" else recovery

        def receive(process, results, phase):
            if phase == "write":
                self.trace.result(self.marker)
            else:
                self.observe(2)
                self.observe(2)
                self.refuse_calls()
                self.trace.result(self.result)
            return results.get_nowait()[1]

        with patch.object(server.driver, "launch", launch), patch.object(server.driver, "receive", receive):
            server.drive("chrome", "origin", "profile", self.trace, lambda row: events.append("advance"))
        self.assertEqual(events, ["write", "kill", "reap", "advance", "recover"])

    def test_refuse_clean_exit(self):
        writer = Mock(pid=10)
        writer.wait.return_value = 0
        with (
            patch.object(server.driver, "launch", return_value=writer) as launch,
            patch.object(server.driver, "receive", return_value=self.marker),
            self.assertRaisesRegex(ValueError, schedule("writer exit")),
        ):
            advance = Mock()
            server.drive("chrome", "origin", "profile", self.trace, advance)
        advance.assert_not_called()
        self.assertEqual(launch.call_count, 1)


class AcceptedEvidenceTests(unittest.TestCase):
    def setUp(self):
        self.rows, self.start = RUNS["continuation"]("accepted"), RUNS["start"]("accepted")
        self.second = self.rows["secondCall"]
        self.before = {"finalizedHeight": self.second["height"], "finalizedHash": self.second["blockHash"]}
        self.previous = {**self.second, **self.before}
        self.retry = {"finalizedHeight": "13", "finalizedHash": "d" * 64}

    def report(self, **changes):
        values = {"start": self.start, "rows": self.rows, "before": self.before, "retry": self.retry, **changes}
        return audit.report(*values.values(), audit.drivers(), "e" * 64, BUILD)

    def test_the_report_names_its_build_and_drivers(self):
        report = self.report()
        self.assertEqual({key: report[key] for key in BUILD}, BUILD)
        self.assertEqual((report["driverSha256"], report["writerSha256"]), (audit.drivers(), "e" * 64))
        self.assertIs(report["releaseApproved"], False)
        self.assertTrue(all(report[name] is True for name in REFUSALS))

    def test_a_run_needs_every_refusal_of_both_workers(self):
        operation = synthetic.operation_raw()
        call = self.rows["call"]
        first = {**dict.fromkeys(FIRST_CLAIMS, True), "acknowledgedHead": None, "privateCommits": 1,
                 "observedHead": call["finalizedHeight"], "finalizedHeight": call["height"], "digest": STATE,
                 "manifestSha256": synthetic.OPERATION["manifestSha256"],
                 "planSha256": synthetic.OPERATION["planSha256"],
                 "finality": {key: self.rows[key] for key in ("deployment", "call")}}
        marker = {"stage": "durableAccepted", "first": first, "second": self.previous}
        recovery = {"observed": self.second, "refusals": dict.fromkeys(server.RECOVERY_REFUSALS, True)}

        def project(marker, recovery):
            return audit.projection(operation, {}, marker, recovery, [self.second] * 2)

        with synthetic.pinned_operation({"compare": audit.projection}, operation):
            self.assertEqual(project(marker, recovery), self.rows)
            with self.assertRaisesRegex(ValueError, "malformed host recovery report"):
                project({**marker, "first": {k: v for k, v in first.items() if k != "signingRefused"}}, recovery)
            for name in server.RECOVERY_REFUSALS:
                refusals = {k: v for k, v in recovery["refusals"].items() if k != name}
                with self.subTest(name=name), self.assertRaisesRegex(ValueError, "malformed host recovery report"):
                    project(marker, {**recovery, "refusals": refusals})

    def test_inclusion_and_head(self):
        audit.compare(self.previous, self.second)
        audit.compare(self.second, self.second)
        for field in ("transactionId", "blockHash", "extrinsicHash", "contractAddress", "finalizedHash"):
            with (
                self.subTest(field=field),
                self.assertRaisesRegex(ValueError, schedule("head consistency" if field == "finalizedHash" else "receipt identity")),
            ):
                audit.compare(self.second, {**self.second, field: "0" * 64})
        with self.assertRaisesRegex(ValueError, schedule("head regression")):
            audit.compare(self.second, self.previous)
        reused = [{"finalizedHeight": "13", "finalizedHash": digest} for digest in (
            audit.worker.FINALITY["GENESIS"], self.start["blockHash"], self.rows["deployment"]["blockHash"])]
        for change, reason in zip(({"before": audit.head(self.second)}, {"retry": self.before},
                       {"before": {**self.before, "finalizedHash": "a" * 64}},
                       {"before": {**self.before, "extra": "1"}}, *({"retry": head} for head in reused)),
                                  ("accepted head order", "head regression", None, "head fields", *["reused block hash"] * 3), strict=True):
            unknown = change.get("before", {}).get("finalizedHash") == "a" * 64
            text = (
                "invalid ScalarWitness finality evidence: finalized block hash"
                if unknown
                else schedule(reason)
            )
            with self.subTest(change=change), self.assertRaisesRegex(ValueError, text):
                self.report(**change)
        with self.assertRaisesRegex(ValueError, schedule("conflicting block height")):
            audit.check_blocks(self.start, self.rows, {**self.before, "finalizedHash": "a" * 64}, self.retry)

    def test_extra_files_are_served_once_and_removed_unchanged(self):
        with tempfile.TemporaryDirectory() as scratch:
            web = Path(scratch).resolve()
            with audit.served(web, {"page": b"page"}):
                self.assertEqual((web / "page").read_bytes(), b"page")
            self.assertEqual(list(web.iterdir()), [])
            with self.assertRaisesRegex(ValueError, "^changed browser input: served asset$"), audit.served(web, {"page": b"page"}):
                (web / "page").write_bytes(b"changed")
            with (
                self.assertRaisesRegex(FileExistsError, "/page'"),
                audit.served(web, {"page": b"page"}),
            ):
                pass

    def test_writer_handoff_is_unique(self):
        source = audit.worker.ROOT / "sdk/web/tests/transaction-replay.mjs"
        self.assertEqual(source.read_text().count(audit.TAIL), 1)
        for text in ("", audit.TAIL * 2):
            with self.assertRaisesRegex(ValueError, schedule("writer tail count")):
                audit.writer(text.encode(), b"fragment")
        emitted = audit.writer(audit.TAIL.encode(), b"fragment")
        self.assertIn(b"return parkAccepted(resumed,", emitted)
        self.assertNotIn(b"checkFollowupWorker", emitted)
        self.assertTrue(emitted.endswith(b"fragment"))

    def test_advance_rejects_equal_head(self):
        height = int(self.previous["finalizedHeight"])
        with (patch.dict(audit.worker.FINALITY, finalized_tip=Mock(side_effect=[(height, ""), (height + 1, "")])),
              patch.object(audit.time, "sleep") as sleep):
            audit.wait_for_head(self.previous)
            sleep.assert_called_once()
        with (
            patch.dict(audit.worker.FINALITY, finalized_tip=lambda: (height, "")),
            patch.object(audit.time, "monotonic", side_effect=[0, 61]),
            self.assertRaisesRegex(TimeoutError, "development ledger did not advance"),
        ):
            audit.wait_for_head(self.previous)


if __name__ == "__main__":
    unittest.main()
