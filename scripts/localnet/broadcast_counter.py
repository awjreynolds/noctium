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


def sent_transactions(body):
    """Return the hash of each transaction in one RPC request, which can be a batch."""
    requests = json.loads(body)
    requests = requests if isinstance(requests, list) else [requests]
    return [hashlib.blake2b(bytes.fromhex(request["params"][0].removeprefix("0x")),
                            digest_size=32).hexdigest()
            for request in requests if request["method"].startswith(SUBMIT)]


class Forward(BaseHTTPRequestHandler):
    protocol_version = "HTTP/1.1"

    def log_message(self, *_arguments):
        pass

    def do_POST(self):
        body = self.rfile.read(int(self.headers["Content-Length"]))
        self.server.note(sent_transactions(body))
        node = http.client.HTTPConnection("127.0.0.1", self.server.node_port, timeout=NODE_SECONDS)
        try:
            node.request("POST", "/", body, {"Content-Type": "application/json"})
            answer = node.getresponse()
            data = answer.read()
        except OSError:
            self.send_error(502)
            return
        finally:
            node.close()
        self.send_response(answer.status)
        self.send_header("Content-Type", "application/json")
        self.send_header("Content-Length", str(len(data)))
        self.end_headers()
        self.wfile.write(data)


class Counter(ThreadingHTTPServer):
    daemon_threads = True

    def __init__(self, port, node_port):
        super().__init__(("127.0.0.1", port), Forward)
        self.node_port = node_port
        self.lock = threading.Lock()
        self.sent = []

    def note(self, transactions):
        with self.lock:
            self.sent += transactions


@contextmanager
def counted(port, node_port):
    """Serve on a loopback port until the block ends. `sent` holds the hashes in their order."""
    with Counter(port, node_port) as counter:
        thread = threading.Thread(target=counter.serve_forever, daemon=True)
        thread.start()
        try:
            yield counter
        finally:
            counter.shutdown()
            thread.join()
