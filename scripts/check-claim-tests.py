"""Run the active private claim tests, including newly added files."""
import subprocess
import sys

from paused_hosts import ROOT, claim_tests

if __name__ == "__main__":
    tests = claim_tests()
    if not tests:
        sys.exit("No active private claim tests")
    subprocess.run([sys.executable, "-B", "-m", "unittest", *tests], cwd=ROOT, check=True)
