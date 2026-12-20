"""Interrupt the dedicated pair CAS test after its durable sync marker."""

import math
import os
from pathlib import Path
import selectors
import signal
import subprocess
import time
from typing import BinaryIO


def _wait_for_marker(stdout: BinaryIO, marker: bytes, timeout: float) -> None:
    deadline = time.monotonic() + timeout
    partial_line = b""
    with selectors.DefaultSelector() as selector:
        selector.register(stdout, selectors.EVENT_READ)
        while True:
            remaining = deadline - time.monotonic()
            if remaining <= 0 or not selector.select(remaining):
                raise ValueError("timed out waiting for pair CAS sync marker")

            chunk = os.read(stdout.fileno(), 4096)
            if not chunk:
                raise ValueError("pair CAS test closed stdout before sync marker")
            *lines, partial_line = (partial_line + chunk).split(b"\n")
            if marker in lines:
                return
            if not marker.startswith(partial_line):
                # Keep a nonmatching prefix until the next newline, without retaining output.
                partial_line = b"\x00"


def interrupt(binary: Path, case: str, env: dict[str, str], timeout: float = 240) -> None:
    """Run one Rust test and require it to die from SIGKILL after the marker."""
    if os.name != "posix":
        raise ValueError("pair CAS interruption requires POSIX")
    if not math.isfinite(timeout) or timeout <= 0:
        raise ValueError("pair CAS interruption timeout must be finite and positive")

    try:
        proc = subprocess.Popen(
            [binary, case, "--exact", "--ignored", "--nocapture", "--color", "never"],
            env=env,
            stdin=subprocess.DEVNULL,
            stdout=subprocess.PIPE,
            stderr=subprocess.DEVNULL,
        )
    except OSError:
        raise ValueError("could not launch pair CAS test") from None

    with proc:
        try:
            assert proc.stdout is not None
            marker = f"NOCTIUM_PAIR_CAS_SYNCED {proc.pid}".encode("ascii")
            _wait_for_marker(proc.stdout, marker, timeout)
            if proc.poll() is not None:
                raise ValueError("pair CAS test exited before interruption")
            proc.kill()
            if proc.wait() != -signal.SIGKILL:
                raise ValueError("pair CAS test did not exit from SIGKILL")
        finally:
            if proc.poll() is None:
                proc.kill()
