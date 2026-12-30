"""Run the bridge with a disposable stand-in executable. Never launch Chrome."""
import os
from pathlib import Path
import select
import signal
import subprocess
import sys
import tempfile
import time
import unittest
from unittest.mock import patch

BRIDGE = Path(__file__).resolve().parent / "generated/inspect-chrome-bridge.mjs"
WAIT = 60
FAKE = """
from pathlib import Path
import os, sys, time
bridge = os.getppid()
Path("arguments").write_text("\\n".join(sys.argv[1:])+"\\n"+os.environ["HOME"])
while os.getppid() == bridge: time.sleep(.05)
"""


class InspectBridge(unittest.TestCase):
    def exercise(self, interrupt):
        with tempfile.TemporaryDirectory() as temp:
            work = Path(temp)
            executable = work / "test-browser"
            executable.write_text("#!" + sys.executable + "\n" + FAKE)
            executable.chmod(0o700)
            (work / "inspect-browser.js").write_text("throw Error('unexpected load')")
            with subprocess.Popen(["node", "--input-type=module", "--eval", BRIDGE.read_text()],
                                  stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                                  cwd=work, env={"PATH": os.environ["PATH"], "CHROME": str(executable), "TMPDIR": str(work)}) as parent:
                try:
                    deadline = time.monotonic() + WAIT
                    args = work / "arguments"
                    while not args.exists() and time.monotonic() < deadline and parent.poll() is None:
                        time.sleep(0.02)
                    self.assertTrue(args.exists())
                    if interrupt:
                        parent.send_signal(signal.SIGTERM)
                    stdout, _ = parent.communicate(timeout=WAIT)
                    self.assertEqual(stdout, b"")
                    self.assertEqual(parent.returncode, 1)
                    command = args.read_text().splitlines()
                    self.assertIn("--use-mock-keychain", command)
                    self.assertIn("--password-store=basic", command)
                    profile = Path(command[-1])
                    self.assertEqual(profile.parent.resolve(), work.resolve())
                    self.assertIn("--user-data-dir=" + str(profile), command)
                    self.assertFalse(profile.exists())
                finally:
                    if parent.poll() is None:
                        parent.kill()

    def test_eof(self):
        self.exercise(False)

    def test_termination(self):
        self.exercise(True)


# Emulate the page protocol through the actual loopback bridge. No Chrome dependency.
PAGE = """
import json, os, sys, time, urllib.request, urllib.parse
from pathlib import Path
bridge = os.getppid()
url = urllib.parse.urlsplit(sys.argv[-1])
origin = "http://" + url.netloc
def post(path, body):
    request = urllib.request.Request(origin + "/" + path + "?" + url.query,
        data=json.dumps(body).encode(), headers={"Origin": origin, "Content-Type": "application/json"})
    with urllib.request.urlopen(request, timeout=60) as response:
        return json.load(response)
for i in range(4):
    post("receive", {})
    payload = {"call": {"public": {}, "private": {}}} if i else {"deploy": {"seedValue": "19"}}
    post("send", dict(payload, attemptId=str(i)*64))
Path("waiting").write_text(os.environ["HOME"])
post("receive", {})
post("send", {"checked": True, "transcriptSha256": "a"*64})
while os.getppid() == bridge: time.sleep(.05)
"""


class FinalReply(unittest.TestCase):
    def run_exchange(self, complete):
        with tempfile.TemporaryDirectory() as temp:
            work = Path(temp)
            executable = work / "test-browser"
            executable.write_text("#!" + sys.executable + "\n" + PAGE)
            executable.chmod(0o700)
            (work / "inspect-browser.js").write_text("")
            with subprocess.Popen(["node", "--input-type=module", "--eval", BRIDGE.read_text()],
                                  stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                                  cwd=work, env={"PATH": os.environ["PATH"], "CHROME": str(executable),
                                                 "TMPDIR": str(work)}) as parent:
                try:
                    for i in range(4):
                        parent.stdin.write(b"{}\n")
                        parent.stdin.flush()
                        self.assertTrue(select.select([parent.stdout], [], [], WAIT)[0], "no reply")
                        self.assertIn(b"attemptId", parent.stdout.readline())
                    marker = work / "waiting"
                    deadline = time.monotonic() + WAIT
                    while not marker.exists() and time.monotonic() < deadline and parent.poll() is None:
                        time.sleep(0.01)
                    self.assertTrue(marker.exists())
                    time.sleep(0.15)
                    out, _ = parent.communicate(b"{}\n" if complete else b"", timeout=WAIT)
                    self.assertEqual(parent.returncode, 0 if complete else 1)
                    self.assertEqual(b"transcriptSha256" in out, complete)
                    self.assertFalse(Path(marker.read_text()).exists())
                finally:
                    if parent.poll() is None:
                        parent.terminate()

    def test_no_reply_is_red(self):
        silent = PAGE.replace('    post("receive", {})', "    time.sleep(3600)", 1)
        self.assertNotEqual(silent, PAGE)
        with (patch.dict(globals(), PAGE=silent, WAIT=2),
              self.assertRaisesRegex(AssertionError, "no reply")):
            self.run_exchange(True)

    def test_a_reply_ends_the_wait(self):
        began = time.monotonic()
        with patch.dict(globals(), WAIT=3600):
            self.run_exchange(True)
        self.assertLess(time.monotonic() - began, WAIT)

    def test_interrupted_final_reply(self):
        self.run_exchange(False)

    def test_final_reply_then_eof(self):
        self.run_exchange(True)


if __name__ == "__main__":
    unittest.main()
