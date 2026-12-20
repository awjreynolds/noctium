"""Keep one loopback provider alive across a private Chrome process restart."""
import functools
import hashlib
import http.server
import json
from pathlib import Path
import queue
import runpy
import subprocess
import threading

from browser_process_driver import drive
from replay_host import unique

WEB_TESTS = Path(__file__).resolve().parents[2] / "web/tests"
profile = runpy.run_path(str(WEB_TESTS / "chrome_profile.py"))["chrome_profile"]
MAX_REQUEST = 12 * 1024 * 1024
MAX_REPLY = 65 * 1024 * 1024


def require(condition):
    if not condition:
        raise ValueError("invalid browser process schedule")


class Schedule:
    """Retain only transaction digests. Never retain request or provider bodies."""

    def __init__(self):
        self.phase = "write"
        self.sent = []
        self.observed = set()
        self.reported = False
        self.failed = False
        self.lock = threading.Lock()
        self.results = queue.Queue(maxsize=1)

    def request(self, request):
        require(not self.reported and not self.failed)
        operation = request["operation"]
        if operation not in ("chain.submit.v1", "chain.observe.v1"):
            return None
        digest = hashlib.sha256(bytes.fromhex(request["transaction"]["transaction"])).hexdigest()
        if operation == "chain.submit.v1":
            require(digest not in self.sent)
            if self.phase == "write":
                require(len(self.sent) < 2)
            else:
                require(len(self.sent) == 2 and self.sent[1] in self.observed)
            self.sent.append(digest)
        return digest

    def response(self, operation, digest, reply):
        if operation == "chain.submit.v1":
            require(reply == {"kind": "submitted", "status": "broadcast"})
        elif operation == "chain.observe.v1" and reply.get("status") == "finalized":
            require(reply["kind"] == "observed" and reply["receipt"]["transactionId"] == digest)
            self.observed.add(digest)

    def result(self, body):
        require(not self.reported and not self.failed)
        if self.phase == "write":
            require(len(self.sent) == 2 and body.get("transactionId") == self.sent[1])
        self.reported = True
        self.results.put_nowait((self.phase, body))

    def transition(self):
        with self.lock:
            require(self.phase == "write" and self.reported and not self.failed)
            self.phase = "recover"
            self.observed.clear()
            self.reported = False

    def verify(self, rows):
        require(self.phase == "recover" and self.reported and not self.failed)
        require(self.sent == [rows[key]["transactionId"] for key in ("deployment", "call", "secondCall")])
        require(set(self.sent[1:]) <= self.observed)


class Handler(http.server.SimpleHTTPRequestHandler):
    def log_message(self, *_args):
        pass

    def do_POST(self):
        if (self.headers.get("Origin") != self.server.origin
                or self.headers.get("Content-Type") != "application/json"
                or self.path not in {"/provider", "/result"}):
            self.send_error(403)
            return
        schedule = self.server.schedule
        try:
            length = int(self.headers.get("Content-Length", "0"))
            require(0 < length <= (MAX_REQUEST - 1 if self.path == "/provider" else 16384))
            body = self.rfile.read(length)
            require(len(body) == length and b"\n" not in body and b"\r" not in body)
            data = json.loads(body, object_pairs_hook=unique)
            require(type(data) is dict)
            with schedule.lock:
                if self.path == "/result":
                    schedule.result(data)
                    reply = b"{}"
                else:
                    digest = schedule.request(data)
                    provider = self.server.provider
                    provider.stdin.write(body + b"\n")
                    provider.stdin.flush()
                    reply = provider.stdout.readline(MAX_REPLY + 1)
                    require(reply.endswith(b"\n") and len(reply) <= MAX_REPLY)
                    if digest is not None:
                        schedule.response(data["operation"], digest, json.loads(reply, object_pairs_hook=unique))
        except (ValueError, KeyError, AttributeError, OSError, RecursionError, TypeError, queue.Full):
            with schedule.lock:
                schedule.failed = True
                if schedule.results.empty():
                    schedule.results.put_nowait((schedule.phase, {"passed": False}))
            self.send_error(502)
            return
        self.send_response(200)
        self.send_header("Content-Type", "application/json")
        self.send_header("Content-Length", str(len(reply)))
        self.end_headers()
        try:
            self.wfile.write(reply)
        except (BrokenPipeError, ConnectionResetError):
            # The controller kills the writer immediately after receiving its marker.
            pass


def run(web, provider, endpoint, parameters, chrome):
    handler = functools.partial(Handler, directory=str(web))
    with http.server.ThreadingHTTPServer(("127.0.0.1", 0), handler) as server:
        server.origin = f"http://127.0.0.1:{server.server_port}"
        server.schedule = schedule = Schedule()
        with subprocess.Popen([provider, endpoint, parameters], stdin=subprocess.PIPE,
                              stdout=subprocess.PIPE, stderr=subprocess.DEVNULL) as process:
            server.provider = process
            thread = threading.Thread(target=server.serve_forever, daemon=True)
            thread.start()
            try:
                with profile(prefix="noctium-chrome-process-") as directory:
                    result = drive(chrome, server.origin, directory, schedule.results, schedule.transition)
            finally:
                server.shutdown()
                thread.join()
                if process.poll() is None:
                    process.terminate()
                    try:
                        process.wait(timeout=5)
                    except subprocess.TimeoutExpired:
                        process.kill()
        return result, schedule
