"""Run Lean and accept only an answer: exit code 0, or 1 with its errors."""

import shutil
import subprocess


def lean(*args, cwd=None):
    """Return the finished run. A crash is no answer and raises an error."""
    if shutil.disk_usage(".").free < 60 * 2**30:
        raise RuntimeError("less than 60 GiB free")
    result = subprocess.run(["lean", *args], capture_output=True, text=True, timeout=180, cwd=cwd)
    if result.returncode not in (0, 1):
        source = args[-1] if args else "no file"
        raise RuntimeError(
            f"Lean stopped with exit code {result.returncode} in {source}\n"
            f"{result.stdout}{result.stderr}"
        )
    return result
