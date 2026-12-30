"""Start a program again through the build queue of this computer, when it has one.

The queue is .lake/heavy.py of the main checkout. It limits how many builds run at once and how much
memory they hold. A program that already runs inside the queue goes on: a second place could wait
for the first one forever.
"""

import os
from pathlib import Path
import subprocess
import sys


def find(root):
    """Return the queue of the main checkout, or None."""
    done = subprocess.run(["git", "rev-parse", "--path-format=absolute", "--git-common-dir"], cwd=root,
                          capture_output=True, text=True, check=False)
    queue = Path(done.stdout.strip()).parent / ".lake/heavy.py"
    return queue if done.returncode == 0 and queue.is_file() else None


def ancestors(pid):
    """Yield the command of each process above this one."""
    while pid > 1:
        row = subprocess.run(["ps", "-o", "ppid=,command=", "-p", str(pid)], capture_output=True, text=True,
                             check=False).stdout.split(None, 1)
        if len(row) != 2:
            return
        pid = int(row[0])
        yield row[1]


def enter(root):
    """Replace this process by the same program in the queue. Return when there is none, or inside it."""
    queue = find(root)
    if queue and not any(str(queue) in command.split() for command in ancestors(os.getppid())):
        os.execv(sys.executable, [sys.executable, str(queue), sys.executable, "-B", *sys.argv])
