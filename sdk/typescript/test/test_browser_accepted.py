"""Checks for Chrome interruption at the second accepted call."""
from copy import deepcopy
import json
import unittest
from unittest.mock import Mock, patch

import accepted_process_server as server
import replay_browser_accepted as audit
from test_browser_process_server import SUBMIT, OBSERVE, request, sent, digest


def observed(n):
    return {"kind": "observed", "status": "finalized", "receipt": {
        "event": "Call" if n else "Deploy", "transactionId": digest(n), "contractAddress": "1" * 64,
        "height": n + 4, "blockHash": "2" * 64, "finalizedHeight": n + 4, "finalizedHash": "2" * 64,
        "extrinsicHash": "3" * 64, "extrinsicIndex": 0, "contractState": [n],
    }}


class AcceptedScheduleTests(unittest.TestCase):
    def setUp(self):
        self.trace = server.AcceptedSchedule()
        for n in range(3):
            sent(self.trace, n)
            self.trace.response(OBSERVE, digest(n), observed(n))
        deploy, first, second = self.trace.before
        self.marker = {"stage": "durableAccepted", "first": {"finality": {"deployment": deploy, "call": first}},
                       "second": second}
        self.result = {"passed": True, "writerLockAvailableOnRestart": True, "observed": deepcopy(second)}

    def restart(self):
        self.trace.result(self.marker)
        self.trace.results.get_nowait()
        self.trace.transition()

    def test_only_fresh_observations_of_second_call(self):
        self.restart()
        for op, n in ((SUBMIT, 3), ("approval.sign.v1", 2), ("funding.native.v1", 2), (OBSERVE, 1)):
            with self.subTest(op=op), self.assertRaises(ValueError):
                self.trace.request(request(op, n))
        for _ in range(2):
            with self.assertRaises(ValueError):
                self.trace.result(self.result)
            key = self.trace.request(request(OBSERVE, 2))
            self.trace.response(OBSERVE, key, observed(2))
        with self.assertRaises(ValueError):
            self.trace.result({**self.result, "observed": self.trace.before[0]})
        with self.assertRaises(ValueError):
            self.trace.result({**self.result, "writerLockAvailableOnRestart": 1})
        self.trace.result(self.result)

    def test_incomplete_or_crossed_marker(self):
        for replacement in [{"stage": "durableUncertain"}, {"second": self.trace.before[1]},
                            {"attemptId": "private"}, {"second": {**self.marker["second"], "height": "11"}}]:
            with self.subTest(keys=list(replacement)), self.assertRaises(ValueError):
                self.trace.result({**self.marker, **replacement})
        with self.assertRaises(ValueError):
            sent(self.trace, 3)
        pending = server.AcceptedSchedule()
        sent(pending, 0)
        with self.assertRaises(ValueError):
            sent(pending, 1)

    def test_recovery_must_distinguish_reload(self):
        self.restart()
        self.trace.response(OBSERVE, digest(2), observed(2))
        later = observed(2)
        later["receipt"].update(finalizedHeight=9, finalizedHash="9" * 64)
        self.trace.response(OBSERVE, digest(2), later)
        with self.assertRaises(ValueError):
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
                for _ in range(2):
                    self.trace.response(OBSERVE, digest(2), observed(2))
                self.trace.result(self.result)
            return results.get_nowait()[1]

        with patch.object(server.driver, "launch", launch), patch.object(server.driver, "receive", receive):
            server.drive("chrome", "origin", "profile", self.trace, lambda row: events.append("advance"))
        self.assertEqual(events, ["write", "kill", "reap", "advance", "recover"])

    def test_refuse_clean_exit(self):
        writer = Mock(pid=10)
        writer.wait.return_value = 0
        with (patch.object(server.driver, "launch", return_value=writer) as launch,
              patch.object(server.driver, "receive", return_value=self.marker), self.assertRaises(ValueError)):
            advance = Mock()
            server.drive("chrome", "origin", "profile", self.trace, advance)
        advance.assert_not_called()
        self.assertEqual(launch.call_count, 1)


class AcceptedEvidenceTests(unittest.TestCase):
    def setUp(self):
        self.raw = audit.RECORD.read_bytes()
        self.data = audit.review(self.raw, audit.PIN)
        self.second = self.data["receipts"]["secondCall"]
        self.previous = {**self.second, **self.data["acceptedHead"]}

    def reject(self, data):
        raw = (json.dumps(data, sort_keys=True) + "\n").encode()
        with self.assertRaises((ValueError, audit.worker.HOSTS["HISTORY"]["EvidenceError"])):
            audit.review(raw, audit.worker.sha(raw))

    def test_inclusion_and_head(self):
        audit.compare(self.previous, self.second)
        audit.compare(self.second, self.second)
        for field in ("transactionId", "blockHash", "extrinsicHash", "contractAddress", "finalizedHash"):
            with self.subTest(field=field), self.assertRaises(ValueError):
                audit.compare(self.second, {**self.second, field: "0" * 64})
        with self.assertRaises(ValueError):
            audit.compare(self.second, self.previous)
        self.reject({**self.data, "acceptedHead": audit.head(self.second)})
        self.reject({**self.data, "terminalHead": audit.head(self.previous)})

        for digest in (audit.worker.FINALITY["GENESIS"], self.data["start"]["blockHash"],
                       self.data["receipts"]["deployment"]["blockHash"]):
            with self.subTest(reused=digest):
                self.reject({**self.data, "terminalHead": {"finalizedHeight": "12", "finalizedHash": digest}})
        self.reject({**self.data, "acceptedHead": {**self.data["acceptedHead"], "finalizedHash": "a" * 64}})

        # Exercise the height index independently of receipt validation.
        with self.assertRaises(ValueError):
            audit.check_blocks(self.data["start"], self.data["receipts"],
                               {**self.data["acceptedHead"], "finalizedHash": "a" * 64},
                               self.data["terminalHead"])

    def test_reject_earlier_run_and_changed_private_outcome(self):
        with self.assertRaisesRegex(ValueError, "unreviewed accepted"):
            audit.review(self.raw, "0" * 64)
        for key, value in [("privateRevisionAfterRecovery", "r1"), ("freshPrivateExchanges", True),
                           ("terminalReloadStable", False), ("browserMainProcessKilled", 1),
                           ("writerSha256", "0" * 64), ("priorProcessSha256", "1" * 64),
                           ("releaseApproved", True), ("attemptId", "private")]:
            with self.subTest(key=key):
                self.reject({**self.data, key: value})
        for report in audit.history():
            changed = deepcopy(self.data)
            changed["receipts"]["call"]["transactionId"] = report["receipts"]["secondCall"]["transactionId"]
            self.reject(changed)

    def test_writer_handoff_is_unique(self):
        for text in ("", audit.TAIL * 2):
            with self.assertRaises(ValueError):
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
        with (patch.dict(audit.worker.FINALITY, finalized_tip=lambda: (height, "")),
              patch.object(audit.time, "monotonic", side_effect=[0, 61]), self.assertRaises(TimeoutError)):
            audit.wait_for_head(self.previous)
