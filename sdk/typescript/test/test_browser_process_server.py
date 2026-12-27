"""Check the two Chrome launches against a single ordered provider trace."""
import hashlib
import unittest

from browser_process_server import Schedule

SUBMIT = "chain.submit.v1"
OBSERVE = "chain.observe.v1"
ACK = {"kind": "submitted", "status": "broadcast"}


def request(op, n):
    return {"operation": op, "transaction": {"transaction": bytes([n]).hex()}}


def digest(n):
    return hashlib.sha256(bytes([n])).hexdigest()


def sent(schedule, n):
    key = schedule.request(request(SUBMIT, n))
    schedule.response(SUBMIT, key, ACK)


def observed(schedule, n):
    key = schedule.request(request(OBSERVE, n))
    schedule.response(OBSERVE, key, {"kind": "observed", "status": "finalized",
                                     "receipt": {"transactionId": digest(n)}})


class ProviderSchedule(unittest.TestCase):
    def setUp(self):
        self.trace = Schedule()
        self.rows = {role: {"transactionId": digest(n)}
                     for n, role in enumerate(("deployment", "call", "secondCall"))}
        sent(self.trace, 0)
        observed(self.trace, 0)
        sent(self.trace, 1)

    def restart(self):
        self.trace.result({"stage": "durableUncertain", "transactionId": digest(1)})
        self.trace.results.get_nowait()
        self.trace.transition()

    def test_ordered_audited_chain(self):
        self.restart()
        observed(self.trace, 1)
        sent(self.trace, 2)
        observed(self.trace, 2)
        self.trace.result({"passed": True})
        self.trace.verify(self.rows)
        for key in self.rows:
            with (
                self.subTest(key=key),
                self.assertRaisesRegex(ValueError, "^invalid browser process schedule: receipt order$"),
            ):
                self.trace.verify({**self.rows, key: {"transactionId": digest(10)}})
        with self.assertRaisesRegex(ValueError, "^invalid browser process schedule: request after report$"):
            self.trace.request(request(OBSERVE, 1))

    def test_crossed_marker_or_extra_write(self):
        with self.assertRaisesRegex(ValueError, "^invalid browser process schedule: write transaction$"):
            self.trace.result({"transactionId": digest(0)})
        with self.assertRaisesRegex(ValueError, "^invalid browser process schedule: write submission count$"):
            sent(self.trace, 2)

    def test_recovery_requires_fresh_finality_before_followup(self):
        observed(self.trace, 1)
        self.restart()
        self.trace.response(OBSERVE, digest(1), {"kind": "observed", "status": "pending"})
        with self.assertRaisesRegex(ValueError, "^invalid browser process schedule: missing fresh observation$"):
            sent(self.trace, 2)
        observed(self.trace, 1)
        with self.assertRaisesRegex(ValueError, "^invalid browser process schedule: duplicate submission$"):
            sent(self.trace, 1)
        sent(self.trace, 2)
        with self.assertRaisesRegex(ValueError, "^invalid browser process schedule: recovery submission count$"):
            sent(self.trace, 3)
        self.trace.result({"passed": True})
        with self.assertRaisesRegex(ValueError, "^invalid browser process schedule: missing finality$"):
            self.trace.verify(self.rows)

    def test_provider_reply_must_match_request(self):
        for status in ("uncertain", "rejected"):
            with (
                self.subTest(status=status),
                self.assertRaisesRegex(ValueError, "^invalid browser process schedule: broadcast reply$"),
            ):
                self.trace.response(SUBMIT, digest(1), {**ACK, "status": status})
        with self.assertRaisesRegex(ValueError, "^invalid browser process schedule: observed transaction$"):
            self.trace.response(OBSERVE, digest(1), {"kind": "observed", "status": "finalized",
                                                      "receipt": {"transactionId": digest(2)}})


if __name__ == "__main__":
    unittest.main()
