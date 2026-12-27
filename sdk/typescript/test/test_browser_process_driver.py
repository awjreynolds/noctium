"""Exercise the Chrome process boundary without starting Chrome or a ledger."""

from copy import deepcopy
from pathlib import Path
import queue
import signal
import subprocess
import unittest
from unittest.mock import patch
from urllib.parse import parse_qs, urlparse

import browser_process_driver as driver


CHROME = Path("/test/chrome")
ORIGIN = "http://127.0.0.1:4321"
PROFILE = Path("/test/shared profile")
TRANSACTION = "a" * 64
MARKER = {"stage": "durableUncertain", "transactionId": TRANSACTION}
RECOVERED = {
    "passed": True,
    "workerRestarted": True,
    "writerLockAvailableOnRestart": True,
    "finality": {"call": {"transactionId": TRANSACTION}},
}


class Browser:
    def __init__(self, events, phase):
        self.events = events
        self.phase = phase
        self.pid = 111 if phase == "write" else 222
        self.returncode = None
        self.kill_status = -signal.SIGKILL
        self.stubborn = False
        self.exit_status = None

    def poll(self):
        return self.returncode

    def kill(self):
        self.events.append((self.phase, "kill"))
        self.exit_status = self.kill_status

    def terminate(self):
        self.events.append((self.phase, "terminate"))
        if not self.stubborn:
            self.exit_status = -signal.SIGTERM

    def wait(self, timeout):
        if self.returncode is None:
            if self.exit_status is None:
                self.events.append((self.phase, "wait timeout"))
                raise subprocess.TimeoutExpired(CHROME, timeout)
            self.returncode = self.exit_status
        self.events.append((self.phase, "reaped", self.returncode))
        return self.returncode


class Run:
    def __init__(self):
        self.events = []
        self.commands = []
        self.writer = Browser(self.events, "write")
        self.recovery = Browser(self.events, "recover")
        self.results = queue.Queue()
        self.marker = dict(MARKER)
        self.recovered = deepcopy(RECOVERED)
        self.writer_phase = "write"
        self.recovery_phase = "recover"
        self.transition_error = None
        self.exit_after_report = None

    def start(self, command, **opts):
        url = urlparse(command[-1])
        (phase,) = parse_qs(url.query)["phase"]
        self.events.append((phase, "start"))
        self.commands.append((command, opts))
        return {"write": self.writer, "recover": self.recovery}[phase]

    def transition(self):
        self.events.append(("transition",))
        if self.transition_error is not None:
            raise self.transition_error

    def drive(self):
        if self.marker is not None:
            self.results.put_nowait((self.writer_phase, self.marker))
        if self.recovered is not None:
            self.results.put_nowait((self.recovery_phase, self.recovered))
        # Consume phase results immediately. An empty queue simulates a timeout.
        get = self.results.get

        def report(**_options):
            phase, payload = get(block=False)
            if phase == self.exit_after_report:
                {"write": self.writer, "recover": self.recovery}[phase].returncode = 0
            return phase, payload

        with (
            patch.object(driver.subprocess, "Popen", side_effect=self.start),
            patch.object(self.results, "get", side_effect=report),
        ):
            return driver.drive(CHROME, ORIGIN, PROFILE, self.results, self.transition)


class BrowserProcessDriver(unittest.TestCase):
    def test_kills_writer_before_transition_and_launches_live_recovery_in_same_profile(self):
        run = Run()
        result = run.drive()

        self.assertEqual(run.events, [
            ("write", "start"),
            ("write", "kill"),
            ("write", "reaped", -signal.SIGKILL),
            ("transition",),
            ("recover", "start"),
            ("recover", "terminate"),
            ("recover", "reaped", -signal.SIGTERM),
        ])
        self.assertEqual(result, {**RECOVERED, "browserMainProcessKilled": True, "freshBrowserProcess": True})
        self.assertEqual(run.recovered, RECOVERED)
        self.assertIsNot(result, run.recovered)
        commands = run.commands
        self.assertEqual(len(commands), 2)
        run_ids = []
        for phase, (command, options) in zip(("write", "recover"), commands, strict=True):
            with self.subTest(phase=phase):
                self.assertEqual(Path(command[0]), CHROME)
                self.assertIn(f"--user-data-dir={PROFILE}", command)
                self.assertIn("--headless", command)
                self.assertIs(options.get("start_new_session"), True)
                for stream in ("stdin", "stdout", "stderr"):
                    self.assertEqual(options.get(stream), subprocess.DEVNULL)
                url = urlparse(command[-1])
                self.assertEqual(f"{url.scheme}://{url.netloc}", ORIGIN)
                self.assertEqual(url.path, "/browser-process.html")
                query = parse_qs(url.query)
                self.assertEqual(query["phase"], [phase])
                (run_id,) = query["runId"]
                self.assertRegex(run_id, r"^[0-9a-f]{32}$")
                run_ids.append(run_id)
        self.assertEqual(run_ids[0], run_ids[1])

    def test_bad_marker_or_phase_cleans_writer_without_transition(self):
        for phase, marker, reason in [
            ("recover", MARKER, "phase"),
            ("write", {**MARKER, "stage": "beforeCommit"}, "marker stage"),
            ("write", {**MARKER, "transactionId": "A" * 64}, "transaction id"),
            ("write", {**MARKER, "transactionId": TRANSACTION[:-1]}, "transaction id"),
            ("write", {"passed": True}, "marker fields"),
            ("write", {**MARKER, "unexpected": True}, "marker fields"),
            ("write", None, "phase"),
        ]:
            with self.subTest(phase=phase, marker=marker):
                run = Run()
                run.writer_phase, run.marker = phase, marker
                with self.assertRaisesRegex(RuntimeError, f"^browser writer report rejected: {reason}$"):
                    run.drive()
                self.assertEqual(run.events, [
                    ("write", "start"), ("write", "terminate"), ("write", "reaped", -signal.SIGTERM),
                ])

    def test_requires_sigkill_exit_before_transition(self):
        for status in (0, -signal.SIGTERM):
            with self.subTest(status=status):
                run = Run()
                run.writer.kill_status = status
                with self.assertRaisesRegex(RuntimeError, "browser writer kill failed"):
                    run.drive()
                self.assertEqual(run.events, [("write", "start"), ("write", "kill"), ("write", "reaped", status)])

    def test_rejects_writer_already_exited_before_kill(self):
        for exited_on_start in (True, False):
            with self.subTest(exited_on_start=exited_on_start):
                run = Run()
                if exited_on_start:
                    run.writer.returncode = 0
                else:
                    run.exit_after_report = "write"
                reason = "exited before report" if exited_on_start else "exited after report"
                with self.assertRaisesRegex(RuntimeError, f"^browser writer report rejected: {reason}$"):
                    run.drive()
                self.assertEqual(run.events, [("write", "start")])

    def test_failed_transition_does_not_launch_recovery_or_leak_error(self):
        run = Run()
        run.transition_error = OSError("unreleased profile details")
        with self.assertRaisesRegex(
            RuntimeError, "browser server phase transition failed"
        ) as raised:
            run.drive()
        self.assertNotIn("unreleased profile details", str(raised.exception))
        self.assertTrue(raised.exception.__suppress_context__)
        self.assertEqual(run.events, [
            ("write", "start"), ("write", "kill"), ("write", "reaped", -signal.SIGKILL), ("transition",),
        ])

    def test_requires_matching_call_and_strict_recovery_flags(self):
        for phase, recovered, reason in [
            ("write", RECOVERED, "phase"),
            ("recover", {**RECOVERED, "finality": {"call": {"transactionId": "b" * 64}}}, "call transaction"),
            ("recover", {**RECOVERED, "finality": {}}, "call receipt"),
            *[("recover", {**RECOVERED, flag: 1}, flag) for flag in ("passed", "workerRestarted", "writerLockAvailableOnRestart")],
        ]:
            with self.subTest(phase=phase, recovered=recovered):
                run = Run()
                run.recovery_phase, run.recovered = phase, recovered
                with self.assertRaisesRegex(RuntimeError, f"^browser recovery report rejected: {reason}$"):
                    run.drive()
                self.assertEqual(run.events[-2:], [("recover", "terminate"), ("recover", "reaped", -signal.SIGTERM)])

    def test_rejects_result_from_recovery_process_that_already_exited(self):
        run = Run()
        run.exit_after_report = "recover"
        with self.assertRaisesRegex(RuntimeError, "^browser recovery report rejected: exited after report$"):
            run.drive()
        self.assertEqual(run.events[-1], ("recover", "start"))

    def test_rejects_recovery_launch_with_writer_pid(self):
        run = Run()
        run.recovery.pid = run.writer.pid
        with self.assertRaisesRegex(RuntimeError, "^browser recovery launch failed$"):
            run.drive()
        self.assertEqual(run.events[-3:], [
            ("recover", "start"), ("recover", "terminate"), ("recover", "reaped", -signal.SIGTERM),
        ])

    def test_recovery_timeout_escalates_cleanup_to_kill_and_reap(self):
        run = Run()
        run.recovered = None
        run.recovery.stubborn = True
        with self.assertRaisesRegex(RuntimeError, "^browser recovery report rejected: timeout$"):
            run.drive()
        self.assertEqual(run.events[-5:], [
            ("recover", "start"),
            ("recover", "terminate"),
            ("recover", "wait timeout"),
            ("recover", "kill"),
            ("recover", "reaped", -signal.SIGKILL),
        ])


if __name__ == "__main__":
    unittest.main()
