"""Serve test assets on loopback with an optional single-use public intent handoff."""
import functools
import hashlib
import http.client
import http.server
import json
import os
from pathlib import Path
import queue
import secrets
import subprocess
import sys
import threading

from chrome_profile import chrome_profile

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "typescript/test"))
from replay_host import journal_passed, proof_passed, unique

results = queue.Queue(maxsize=1)
mode = sys.argv[3] if len(sys.argv) > 3 else "--proof"
if len(sys.argv) > 4 or mode not in {
        "--proof", "--capture-public-intent", "--journal", "--installed-normal", "--installed-broken"}:
    sys.exit("Unknown Chrome replay mode")
capture = mode == "--capture-public-intent"
nonce = secrets.token_hex(16) if capture else None
fragment = f"#public-intent={nonce}" if capture else ""


class Handler(http.server.SimpleHTTPRequestHandler):
    def log_message(self, *_args):
        pass

    def do_POST(self):
        if self.headers.get("Origin") != f"http://127.0.0.1:{self.server.server_port}":
            self.send_error(403)
            return
        size = int(self.headers.get("Content-Length", "0"))
        if capture and self.path == f"/public-intent/{nonce}" and 0 < size <= 65536:
            # Keep the canonical public proof outside the served directory.
            path = Path(self.directory).resolve().parent / "chrome.intent"
            try:
                fd = os.open(path, os.O_CREAT | os.O_EXCL | os.O_WRONLY, 0o600)
            except FileExistsError:
                self.send_error(409)
                return
            with os.fdopen(fd, "wb") as output:
                output.write(self.rfile.read(size))
            self.send_response(204)
            self.end_headers()
            return
        if self.path != "/result":
            self.send_error(403)
            return
        if not 0 < size < 1024:
            self.send_error(400)
            return
        try:
            result = json.loads(self.rfile.read(size), object_pairs_hook=unique)
        except ValueError:
            self.send_error(400)
            return
        results.put_nowait(result)
        self.send_response(204)
        self.end_headers()


def reject_duplicate_verdicts(port):
    # Exercise the actual endpoint before Chrome sends the sole accepted result.
    cases = (
        b'{"passed":false,"passed":true}',
        br'{"passed":true,"publicIntentSha256":"a","publicIntentSha\u003256":"b"}',
    )
    for case in cases:
        connection = http.client.HTTPConnection("127.0.0.1", port, timeout=5)
        try:
            connection.request("POST", "/result", case, {"Origin": f"http://127.0.0.1:{port}"})
            if connection.getresponse().status != 400 or not results.empty():
                sys.exit("Chrome accepted an ambiguous verdict")
        finally:
            connection.close()
    return len(cases)


handler = functools.partial(Handler, directory=sys.argv[1])
with http.server.ThreadingHTTPServer(("127.0.0.1", 0), handler) as server:
    threading.Thread(target=server.serve_forever, daemon=True).start()
    try:
        if capture:
            rejected = reject_duplicate_verdicts(server.server_port)
        with chrome_profile(prefix="noctium-proof-") as profile:
            browser = subprocess.Popen([
                sys.argv[2], "--headless", "--no-first-run", "--disable-background-networking",
                f"--user-data-dir={profile}", f"http://127.0.0.1:{server.server_port}/index.html{fragment}",
            ], stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
            try:
                result = results.get(timeout=90)
            finally:
                browser.terminate()
                try:
                    browser.wait(timeout=10)
                except subprocess.TimeoutExpired:
                    browser.kill()
                    browser.wait()
    finally:
        server.shutdown()
if capture:
    body = Path(sys.argv[1]).resolve().parent / "chrome.intent"
    expected = {
        "passed": True, "calls": ["cache", "cache", "lookup", "cache", "lookup"],
        "publicBytes": body.stat().st_size,
        "publicIntentSha256": hashlib.sha256(body.read_bytes()).hexdigest(),
        "staleReplyRejected": True, "pendingCancellation": True,
    }
    if json.dumps(result, sort_keys=True) != json.dumps(expected, sort_keys=True):
        sys.exit("Chrome public proof handoff failed")
    result["duplicateVerdictKeysRejected"] = rejected
elif mode == "--journal":
    if not journal_passed(result):
        sys.exit("Chrome journal replay failed")
elif not proof_passed(result, mode):
    sys.exit("Chrome proof replay failed")
print(json.dumps(result))
