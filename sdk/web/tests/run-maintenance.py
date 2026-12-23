"""Run one maintenance change in headless Chrome and relay its signing requests.

The parent process holds the owner key. It sends one configuration line, answers each
signing request with a signature line, and reads one report line at the end.
"""
import argparse
import functools
import http.server
import json
import queue
import re
import runpy
import subprocess
import sys
import threading
from pathlib import Path

from chrome_profile import chrome_profile

LOCALNET = runpy.run_path(str(Path(__file__).with_name("run-localnet.py")))
MAX_REPLY = LOCALNET["MAX_REPLY"]
LIMITS = {"/provider": LOCALNET["MAX_REQUEST"], "/sign": 16 * 1024, "/result": 16 * 1024 * 1024}
DEADLINE = 420


class Relay:
    """Pass one request at a time to the provider or the owner's process."""

    def __init__(self, provider):
        self.provider = provider
        self.lock = threading.Lock()
        self.submissions = 0
        self.results = queue.Queue(maxsize=1)

    def provide(self, body, request):
        self.submissions += request.get("operation") == "chain.submit.v1"
        self.provider.stdin.write(body + b"\n")
        self.provider.stdin.flush()
        reply = self.provider.stdout.readline(MAX_REPLY + 1)
        if not reply.endswith(b"\n") or len(reply) > MAX_REPLY:
            raise ValueError("invalid provider response")
        return reply

    def sign(self, request):
        if set(request) != {"signingBytesHex"} or not re.fullmatch("(?:[0-9a-f]{2})+", request["signingBytesHex"]):
            raise ValueError("invalid signing request")
        print(json.dumps(request), flush=True)
        signature = sys.stdin.readline().strip()
        if not re.fullmatch("(?:[0-9a-f]{2})+", signature):
            raise ValueError("missing owner signature")
        return json.dumps({"signatureHex": signature}).encode()

    def reply(self, path, body, agent):
        request = json.loads(body, object_pairs_hook=LOCALNET["unique"])
        if type(request) is not dict:
            raise ValueError("expected an object")
        if path == "/result":
            self.results.put_nowait((request, agent))
            return b"{}"
        with self.lock:
            return self.provide(body, request) if path == "/provider" else self.sign(request)


class Handler(http.server.SimpleHTTPRequestHandler):
    def __init__(self, *args, relay, config, **kwargs):
        self.relay, self.config = relay, config
        super().__init__(*args, **kwargs)

    def log_message(self, *_args):
        pass

    def send_json(self, body):
        self.send_response(200)
        self.send_header("Content-Type", "application/json")
        self.send_header("Content-Length", str(len(body)))
        self.end_headers()
        self.wfile.write(body)

    def do_GET(self):
        # The configuration carries journal records, so it stays out of the served directory.
        if self.path == "/config.json":
            self.send_json(self.config)
        else:
            super().do_GET()

    def do_POST(self):
        origin = f"http://127.0.0.1:{self.server.server_port}"
        if self.headers.get("Origin") != origin or self.headers.get("Content-Type") != "application/json":
            self.send_error(403)
            return
        if self.path not in LIMITS:
            self.send_error(404)
            return
        try:
            length = int(self.headers.get("Content-Length", "0"))
            if not 0 < length <= LIMITS[self.path]:
                raise ValueError("invalid request size")
            body = self.rfile.read(length)
            if len(body) != length or b"\n" in body or b"\r" in body:
                raise ValueError("expected one JSON line")
            reply = self.relay.reply(self.path, body, self.headers.get("User-Agent", ""))
        except (ValueError, TypeError, OSError, RecursionError, queue.Full):
            self.send_error(502)
            return
        self.send_json(reply)


def report(result, agent, submissions):
    """Add what this server saw itself to the page's result."""
    if "error" in result:
        stage = result["error"]
        known = type(stage) is str and re.fullmatch("[A-Za-z_]{1,64}", stage)
        raise SystemExit(f"browser_maintenance_{stage if known else 'page'}_failed")
    chrome = re.search(r"\b(?:Headless)?Chrome/([0-9]+(?:\.[0-9]+){0,3})\b", agent)
    if not chrome:
        raise SystemExit("browser_maintenance_agent_failed")
    return {**result, "submissions": submissions, "chrome": chrome[1]}


def run(args, config):
    stop = LOCALNET["stop"]
    provider = subprocess.Popen([args.provider, args.endpoint, args.parameters],
                                stdin=subprocess.PIPE, stdout=subprocess.PIPE)
    relay = Relay(provider)
    handler = functools.partial(Handler, directory=str(args.site), relay=relay, config=config)
    try:
        with http.server.ThreadingHTTPServer(("127.0.0.1", 0), handler) as server:
            thread = threading.Thread(target=server.serve_forever, daemon=True)
            thread.start()
            try:
                with chrome_profile(prefix="noctium-chrome-") as profile:
                    browser = subprocess.Popen(
                        [args.chrome, "--headless", "--no-first-run", "--disable-background-networking",
                         f"--user-data-dir={profile}", f"http://127.0.0.1:{server.server_port}/maintenance.html"],
                        stdin=subprocess.DEVNULL, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
                    try:
                        result, agent = relay.results.get(timeout=DEADLINE)
                    except queue.Empty:
                        raise SystemExit("browser_maintenance_deadline_failed") from None
                    finally:
                        stop(browser)
            finally:
                server.shutdown()
                thread.join()
    finally:
        stop(provider)
        provider.stdin.close()
        provider.stdout.close()
    return report(result, agent, relay.submissions)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("site", "provider", "parameters", "chrome"):
        parser.add_argument("--" + name, required=True, type=Path)
    parser.add_argument("--endpoint", required=True)
    args = parser.parse_args()
    config = sys.stdin.readline().strip().encode()
    print(json.dumps(run(args, config), allow_nan=False), flush=True)


if __name__ == "__main__":
    main()
