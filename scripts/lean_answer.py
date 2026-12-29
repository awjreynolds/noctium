"""Run Lean and accept only an answer: exit code 0, or 1 with its errors."""

import shutil
import subprocess


def lean(*args, cwd=None, free_gib=60):
    """Return the finished run. A crash is no answer and raises an error."""
    if shutil.disk_usage(".").free < free_gib * 2**30:
        raise RuntimeError(f"less than {free_gib} GiB free")
    result = subprocess.run(["lean", *args], capture_output=True, text=True, timeout=180, cwd=cwd)
    if result.returncode not in (0, 1):
        source = args[-1] if args else "no file"
        raise RuntimeError(
            f"Lean stopped with exit code {result.returncode} in {source}\n"
            f"{result.stdout}{result.stderr}"
        )
    return result
