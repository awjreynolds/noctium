"""Run with python3 tests/compiler-core/test_editor.py after lake build noctium."""

import json
import os
from pathlib import Path
import subprocess
import tempfile
import threading
import unittest

ROOT = Path(__file__).resolve().parents[2]
CLI = ROOT / ".lake/build/bin/noctium"
REFUSED = "  output answer := disclose(tuple(map([tuple(small, small)], fun item => text)))\n"
ACCEPTED = "  output answer := disclose(tuple(map([tuple(small, small)], fun item => item)))\n"
CIRCUIT = "\nnoctium_witness_circuit later where\n  public small : UInt 8\n  public text : OpaqueString\n"
SECONDS = 120
FATAL = 2


class LanguageServer:
    def __init__(self):
        listed = subprocess.check_output(["lake", "env"], cwd=ROOT, text=True).splitlines()
        environment = os.environ | dict(line.split("=", 1) for line in listed if "=" in line)
        self.process = subprocess.Popen(["lean", "--server"], cwd=ROOT, env=environment,
                                        stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                                        stderr=subprocess.DEVNULL)
        self.watchdog = threading.Timer(SECONDS, self.process.kill)
        self.watchdog.start()

    def __enter__(self):
        self.send(id="start", method="initialize", params={
            "processId": os.getpid(), "rootUri": ROOT.as_uri(), "capabilities": {}})
        self.wait_for("start")
        self.send(method="initialized", params={})
        return self

    def __exit__(self, *failure):
        self.watchdog.cancel()
        self.process.kill()
        self.process.communicate()

    def send(self, **message):
        body = json.dumps({"jsonrpc": "2.0", **message}).encode()
        self.process.stdin.write(b"Content-Length: %d\r\n\r\n" % len(body) + body)
        self.process.stdin.flush()

    def receive(self):
        size = 0
        while line := self.process.stdout.readline().strip():
            if line.lower().startswith(b"content-length:"):
                size = int(line.split(b":")[1])
        if not size:
            raise RuntimeError("the language server stopped before it answered")
        return json.loads(self.process.stdout.read(size))

    def wait_for(self, request):
        notices = []
        while True:
            message = self.receive()
            if "method" in message:
                notices.append(message)
            elif message.get("id") == request:
                if "error" in message:
                    raise RuntimeError(message["error"])
                return notices

    def diagnostics(self, path):
        uri = path.as_uri()
        self.send(method="textDocument/didOpen", params={"dependencyBuildMode": "never", "textDocument": {
            "uri": uri, "languageId": "lean4", "version": 1, "text": path.read_text()}})
        self.send(id=uri, method="textDocument/waitForDiagnostics",
                  params={"uri": uri, "version": 1})
        notices = self.wait_for(uri)
        while self.unfinished(notices, uri):
            notices.append(self.receive())
        published = [notice["params"]["diagnostics"] for notice in notices
                     if notice.get("method") == "textDocument/publishDiagnostics"
                     and notice["params"]["uri"] == uri]
        return published[-1] if published else []

    def unfinished(self, notices, uri):
        progress = [notice["params"]["processing"] for notice in notices
                    if notice.get("method") == "$/lean/fileProgress"
                    and notice["params"]["textDocument"]["uri"] == uri]
        return not progress or any(part.get("kind") != FATAL for part in progress[-1])


class EditorTemplate(unittest.TestCase):
    def test_the_template_shows_a_late_refusal_at_its_place(self):
        scratch = ROOT / "build/experiments"
        scratch.mkdir(parents=True, exist_ok=True)
        with tempfile.TemporaryDirectory(dir=scratch) as work, LanguageServer() as server:
            shown = {}
            for name, output in (("Accepted", ACCEPTED), ("Refused", REFUSED)):
                project = Path(work, name)
                subprocess.run([CLI, "new", project], cwd=ROOT, check=True, capture_output=True)
                contract = project / "Contract.lean"
                before = contract.read_text() + CIRCUIT
                contract.write_text(f"{before}{output}end\n")
                shown[name] = [(item["range"]["start"], item["message"])
                               for item in server.diagnostics(contract) if item["severity"] == 1]
            self.assertEqual(shown["Accepted"], [])
            self.assertEqual(len(shown["Refused"]), 1, shown)
            place, message = shown["Refused"][0]
            self.assertEqual(place, {"line": before.count("\n"), "character": 2})
            self.assertIn("unsupported OpaqueString expression in Compress projection", message)


if __name__ == "__main__":
    unittest.main()
