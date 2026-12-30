#!/usr/bin/env python3
"""Contract tests for the pair CAS interruption driver."""

from __future__ import annotations

import contextlib
import io
import math
import os
import runpy
import tempfile
import unittest
from pathlib import Path


DRIVER = Path(__file__).resolve().parents[1] / "scripts/proofs/pair-cas-interruption.py"


@unittest.skipUnless(os.name == "posix", "pair CAS interruption uses POSIX signals")
class PairCasInterruptionTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        namespace = runpy.run_path(str(DRIVER))
        cls.interrupt = staticmethod(namespace["interrupt"])

    def setUp(self) -> None:
        self.tempdir = tempfile.TemporaryDirectory(prefix="pair-cas-interruption-")
        self.root = Path(self.tempdir.name)
        self.binary = self.root / "child.py"
        self.pid_file = self.root / "child.pid"

    def tearDown(self) -> None:
        self.tempdir.cleanup()

    def child(self, body: str) -> None:
        source = "#!/usr/bin/env python3\n" + body
        self.binary.write_text(source, encoding="utf-8")
        self.binary.chmod(0o755)

    def env(self) -> dict[str, str]:
        return {**os.environ, "PAIR_CAS_TEST_PID_FILE": str(self.pid_file)}

    def test_exact_flushed_marker_then_block_is_killed(self) -> None:
        self.child(
            "import os, time\n"
            "open(os.environ['PAIR_CAS_TEST_PID_FILE'], 'w').write(str(os.getpid()))\n"
            "print(f'NOCTIUM_PAIR_CAS_SYNCED {os.getpid()}', flush=True)\n"
            "while True: time.sleep(1)\n"
        )
        self.assertIsNone(self.interrupt(self.binary, "case", self.env(), timeout=60))
        pid = int(self.pid_file.read_text(encoding="utf-8"))
        with self.assertRaisesRegex(ProcessLookupError, r"\[Errno 3\] No such process"):
            os.kill(pid, 0)

    def assert_rejected_quietly(self, body: str, expected: str, timeout: float = 60) -> None:
        self.child(body)
        stdout, stderr = io.StringIO(), io.StringIO()
        with contextlib.redirect_stdout(stdout), contextlib.redirect_stderr(stderr):
            with self.assertRaisesRegex(ValueError, expected):
                self.interrupt(self.binary, "case", self.env(), timeout=timeout)
        self.assertEqual(stdout.getvalue(), "")
        self.assertEqual(stderr.getvalue(), "")
        if self.pid_file.exists():
            with self.assertRaisesRegex(ProcessLookupError, r"\[Errno 3\] No such process"):
                os.kill(int(self.pid_file.read_text(encoding="utf-8")), 0)

    def test_rejects_marker_with_another_pid(self) -> None:
        self.assert_rejected_quietly(
            "import os, time\n"
            "open(os.environ['PAIR_CAS_TEST_PID_FILE'], 'w').write(str(os.getpid()))\n"
            "print(f'NOCTIUM_PAIR_CAS_SYNCED {os.getpid() + 1}', flush=True)\n"
            "while True: time.sleep(1)\n",
            "sync marker",
            timeout=2,
        )

    def test_rejects_marker_embedded_in_other_output(self) -> None:
        self.assert_rejected_quietly(
            "import os, time\n"
            "open(os.environ['PAIR_CAS_TEST_PID_FILE'], 'w').write(str(os.getpid()))\n"
            "print(f'prefix NOCTIUM_PAIR_CAS_SYNCED {os.getpid()}', flush=True)\n"
            "while True: time.sleep(1)\n",
            "sync marker",
            timeout=2,
        )

    def test_rejects_missing_marker(self) -> None:
        self.assert_rejected_quietly(
            "import os, time\n"
            "open(os.environ['PAIR_CAS_TEST_PID_FILE'], 'w').write(str(os.getpid()))\n"
            "os.close(1)\n"
            "while True: time.sleep(1)\n",
            "sync marker",
        )

    def test_rejects_exit_before_marker(self) -> None:
        self.assert_rejected_quietly(
            "import os, sys\n"
            "open(os.environ['PAIR_CAS_TEST_PID_FILE'], 'w').write(str(os.getpid()))\n"
            "print('private diagnostic', flush=True)\n"
            "print('private stderr', file=sys.stderr, flush=True)\n"
            "raise SystemExit(7)\n",
            "sync marker",
        )

    def test_rejects_timeout_without_leaking_child_output(self) -> None:
        self.assert_rejected_quietly(
            "import os, sys, time\n"
            "open(os.environ['PAIR_CAS_TEST_PID_FILE'], 'w').write(str(os.getpid()))\n"
            "print('private diagnostic', file=sys.stderr, flush=True)\n"
            "while True: time.sleep(1)\n",
            "timed out",
            timeout=0.1,
        )

    def test_invalid_timeout_fails_before_launch(self) -> None:
        self.child("raise SystemExit('child should not start')\n")
        for timeout in (0, -1, math.inf, math.nan):
            with (
                self.subTest(timeout=timeout),
                self.assertRaisesRegex(
                    ValueError, "pair CAS interruption timeout must be finite and positive"
                ),
            ):
                self.interrupt(self.binary, "case", self.env(), timeout=timeout)
        self.assertFalse(self.pid_file.exists())


if __name__ == "__main__":
    unittest.main()
