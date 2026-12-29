"""Tell a refusal from a crash."""

from pathlib import Path
import re

CRASH = re.compile(Path(__file__).with_name("crash-reports.txt").read_text().strip())


def refused(run):
    """Say whether a finished run refused its input: exit code 1, and no report of a crash."""
    return run.returncode == 1 and not CRASH.search((run.stdout or "") + (run.stderr or ""))
