"""Forward the RPC of one local node and note every transaction that a host sends to it.

The hosts connect to the counter, not to the node. So one program outside all hosts counts the
broadcasts of Rust, Node and Chrome in the same way, also when a host later loses the answer.
"""
from contextlib import contextmanager
import hashlib
import http.client
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
import json
import threading

SUBMIT = "author_submit"
NODE_SECONDS = 120
OPEN_SECONDS = 150
COUNTER_ERROR = -32099
FRAMING = "the counter takes only a request with a Content-Length, not a chunked one"
UNREADABLE = "the counter cannot read this request"
BROKEN = "the counter could not pass a request on, so this case has failed"


def sent_transactions(body):
    """Return the hash of each transaction in one RPC request, which can be a batch."""
    requests = json.loads(body)
    requests = requests if isinstance(requests, list) else [requests]
    return [hashlib.blake2b(bytes.fromhex(request["params"][0].removeprefix("0x")),
                            digest_size=32).hexdigest()
            for request in requests if request["method"].startswith(SUBMIT)]


def broken_answer(body):
    """Return an RPC error for each request, which names the counter and not the node."""
    requests = json.loads(body)
    error = {"code": COUNTER_ERROR, "message": BROKEN}
    rows = [{"jsonrpc": "2.0", "id": request.get("id"), "error": error}
            for request in (requests if isinstance(requests, list) else [requests])]
    return json.dumps(rows if isinstance(requests, list) else rows[0]).encode()


class Forward(BaseHTTPRequestHandler):
    protocol_version = "HTTP/1.1"

    def log_message(self, *_arguments):
        pass

    def do_POST(self):
        """Forward one request while the counter is open, and refuse it after the end."""
        if not self.server.enter():
            self.send_error(503, "the counter has ended")
            return
        try:
            self.forward()
        finally:
            self.server.leave()

    def forward(self):
        """Note the transactions of one request, and give the host the answer of the node."""
        length = self.headers["Content-Length"] or ""
        if "Transfer-Encoding" in self.headers or not length.isdecimal():
            self.refuse(411, FRAMING)
            return
        body = self.rfile.read(int(length))
        try:
            sent = sent_transactions(body)
        except (AttributeError, IndexError, KeyError, TypeError, ValueError):
            self.refuse(400, UNREADABLE)
            return
        self.server.note(sent)
        status, data = self.node_answer(body)
        try:
            self.answer(status, data)
        except OSError:
            if sent:
                self.server.fail("a host left before it had the answer to its transaction")

    def node_answer(self, body):
        """Return the answer of the node, or after any failure an error that names the counter."""
        if self.server.failures:
            return 200, broken_answer(body)
        node = http.client.HTTPConnection("127.0.0.1", self.server.node_port, timeout=NODE_SECONDS)
        try:
            node.request("POST", "/", body, {"Content-Type": "application/json"})
            answer = node.getresponse()
            return answer.status, answer.read()
        except (OSError, http.client.HTTPException) as error:
            self.server.fail(f"the node gave no answer to the counter: {type(error).__name__}")
            return 200, broken_answer(body)
        finally:
            node.close()

    def refuse(self, status, reason):
        """Refuse a request that the counter cannot count, and fail the case."""
        self.server.fail(reason)
        self.send_error(status, reason)

    def answer(self, status, data):
        self.send_response(status)
        self.send_header("Content-Type", "application/json")
        self.send_header("Content-Length", str(len(data)))
        self.end_headers()
        self.wfile.write(data)


class Counter(ThreadingHTTPServer):
    daemon_threads = True

    def __init__(self, port, node_port):
        super().__init__(("127.0.0.1", port), Forward)
        self.node_port = node_port
        self.changed = threading.Condition()
        self.patience = OPEN_SECONDS
        self.open_requests = 0
        self.ended = False
        self.sent = []
        self.failures = []

    def enter(self):
        """Count one more open request, or say that the counter has ended."""
        with self.changed:
            self.open_requests += not self.ended
            return not self.ended

    def leave(self):
        with self.changed:
            self.open_requests -= 1
            self.changed.notify_all()

    def note(self, transactions):
        with self.changed:
            self.sent += transactions

    def fail(self, reason):
        with self.changed:
            self.failures.append(reason)

    def drain(self, *, end=False):
        """Wait until no request is open, and note a failure when one stays open."""
        with self.changed:
            if not self.changed.wait_for(lambda: self.open_requests == 0, self.patience):
                self.failures.append("a request was still open after the case")
            self.ended = self.ended or end

    def log(self):
        """Return everything that this counter noted from its start to its end."""
        with self.changed:
            return {"sent": list(self.sent), "failures": list(self.failures)}


@contextmanager
def counted(port, node_port):
    """Serve on a loopback port until the block ends, and take no request after that."""
    with Counter(port, node_port) as counter:
        thread = threading.Thread(target=counter.serve_forever, args=(0.05,), daemon=True)
        thread.start()
        try:
            yield counter
        finally:
            counter.drain(end=True)
            counter.shutdown()
            thread.join()
