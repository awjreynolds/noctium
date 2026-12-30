"""Tests for scripts/build_queue.py with a queue that only writes down what it starts."""

from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest

EVERY_PULL_REQUEST = True
SCRIPTS = Path(__file__).resolve().parents[1] / "scripts"
QUEUE = """import os, subprocess, sys
depth = int(os.environ.get("DEPTH", 0))
if depth > 1:
    sys.exit("a second place in the queue")
print("queue", *sys.argv[2:], flush=True)
sys.exit(subprocess.call(sys.argv[1:], env={**os.environ, "DEPTH": str(depth + 1)}))
"""
PROGRAM = """import build_queue, sys
from pathlib import Path
build_queue.enter(Path(__file__).resolve().parent)
print("work", *sys.argv[1:])
sys.exit(3)
"""


class BuildQueue(unittest.TestCase):
    def setUp(self):
        folder = tempfile.TemporaryDirectory()
        self.addCleanup(folder.cleanup)
        self.root = Path(folder.name).resolve() / "main"
        self.root.mkdir()
        self.git("init", "--quiet")
        self.program = self.write(self.root)
        self.queue = self.root / ".lake/heavy.py"

    def git(self, *arguments):
        subprocess.run(["git", "-c", "user.name=a", "-c", "user.email=a@example.invalid", *arguments],
                       cwd=self.root, check=True)

    def write(self, folder):
        shutil.copy(SCRIPTS / "build_queue.py", folder)
        program = folder / "program.py"
        program.write_text(PROGRAM)
        return program

    def add_queue(self):
        self.queue.parent.mkdir()
        self.queue.write_text(QUEUE)

    def run_program(self, *command):
        done = subprocess.run([*command, "one", "two words"], capture_output=True, text=True, check=False)
        self.assertEqual(done.returncode, 3, done.stderr)
        return done.stdout.splitlines()

    def test_without_a_queue_the_program_runs_directly(self):
        self.assertEqual(self.run_program(sys.executable, self.program), ["work one two words"])

    def test_with_a_queue_it_starts_again_inside_it(self):
        self.add_queue()
        self.assertEqual(self.run_program(sys.executable, self.program),
                         [f"queue -B {self.program} one two words", "work one two words"])

    def test_inside_the_queue_it_takes_no_second_place(self):
        self.add_queue()
        lines = self.run_program(sys.executable, self.queue, sys.executable, self.program)
        self.assertEqual(lines, [f"queue {self.program} one two words", "work one two words"])
        script = self.root / "deeper.sh"
        script.write_text(f'"{sys.executable}" "{self.program}" "$@"\nexit $?\n')
        lines = self.run_program(sys.executable, self.queue, "bash", script)
        self.assertEqual([line.split()[0] for line in lines], ["queue", "work"])

    def test_another_worktree_finds_the_queue_of_the_main_checkout(self):
        self.add_queue()
        self.git("commit", "--quiet", "--allow-empty", "-m", "a")
        other = self.root.parent / "other"
        self.git("worktree", "add", "--quiet", str(other))
        self.assertEqual(self.run_program(sys.executable, self.write(other))[0].split()[0], "queue")


if __name__ == "__main__":
    unittest.main()
