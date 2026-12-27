"""Run the prepared browser witness fixture against the loopback development provider."""

import argparse
import functools
import http.server
import json
import queue
import subprocess
import threading
from pathlib import Path

from chrome_profile import chrome_profile

MAX_REQUEST = 12 * 1024 * 1024
MAX_REPLY = 65 * 1024 * 1024


def unique(pairs):
    record = dict(pairs)
    if len(record) != len(pairs):
        raise ValueError("duplicate result field")
    return record


def stop(process):
    if process.poll() is not None:
        return
    process.terminate()
    try:
        process.wait(timeout=5)
    except subprocess.TimeoutExpired:
        process.kill()
        process.wait(timeout=5)


def qualify(web, provider_path, endpoint, parameters, chrome, race, counts=None):
    results = queue.Queue(maxsize=1)
    lock = threading.Lock()
    provider = subprocess.Popen(
        [provider_path, endpoint, parameters], stdin=subprocess.PIPE, stdout=subprocess.PIPE,
    )

    class Handler(http.server.SimpleHTTPRequestHandler):
        def log_message(self, *_args):
            pass

        def do_POST(self):
            origin = f"http://127.0.0.1:{self.server.server_port}"
            if (self.headers.get("Origin") != origin
                    or self.headers.get("Content-Type") != "application/json"):
                self.send_error(403)
                return
            limit = MAX_REQUEST if self.path == "/provider" else 16 * 1024
            if self.path not in {"/provider", "/result"}:
                self.send_error(404)
                return
            try:
                length = int(self.headers.get("Content-Length", "0"))
                if not 0 < length <= limit:
                    raise ValueError("invalid request size")
                body = self.rfile.read(length)
                if len(body) != length or b"\n" in body or b"\r" in body:
                    raise ValueError("expected one JSON line")
                if self.path == "/result":
                    results.put_nowait(json.loads(body, object_pairs_hook=unique))
                    reply = b"{}"
                else:
                    with lock:
                        if counts is not None:
                            operation = json.loads(body, object_pairs_hook=unique)["operation"]
                            counts[operation] = counts.get(operation, 0) + 1
                        provider.stdin.write(body + b"\n")
                        provider.stdin.flush()
                        reply = provider.stdout.readline(MAX_REPLY + 1)
                    if not reply.endswith(b"\n") or len(reply) > MAX_REPLY:
                        raise ValueError("invalid provider response")
            except (ValueError, OSError, RecursionError, queue.Full):
                self.send_error(502)
                return
            self.send_response(200)
            self.send_header("Content-Type", "application/json")
            self.send_header("Content-Length", str(len(reply)))
            self.end_headers()
            self.wfile.write(reply)

    try:
        handler = functools.partial(Handler, directory=str(web))
        with http.server.ThreadingHTTPServer(("127.0.0.1", 0), handler) as server:
            thread = threading.Thread(target=server.serve_forever, daemon=True)
            thread.start()
            try:
                mode = "&race=1" if race else ""
                url = f"http://127.0.0.1:{server.server_port}/witness-smoke.html?localnet=1&report=1{mode}"
                with chrome_profile(prefix="noctium-chrome-") as profile:
                    browser = subprocess.Popen(
                        [chrome, "--headless", "--no-first-run", "--use-mock-keychain", "--password-store=basic", "--disable-background-networking",
                         f"--user-data-dir={profile}", url],
                        stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL,
                    )
                    try:
                        # The follow-up worker proves one more call, for the stale-state check.
                        result = results.get(timeout=300)
                    finally:
                        stop(browser)
            finally:
                server.shutdown()
                thread.join()
    finally:
        stop(provider)
        provider.stdin.close()
        provider.stdout.close()
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--web", required=True, type=Path)
    parser.add_argument("--provider", required=True, type=Path)
    parser.add_argument("--endpoint", required=True)
    parser.add_argument("--parameters", required=True, type=Path)
    parser.add_argument("--chrome", required=True, type=Path)
    parser.add_argument("--race", action="store_true", help="recover and commit through two browser workers")
    args = parser.parse_args()
    result = qualify(args.web, args.provider.resolve(), args.endpoint, args.parameters.resolve(), args.chrome.resolve(), args.race)
    print(json.dumps(result, indent=2))
    if (not result.get("passed") or not result.get("workerRestarted")
            or args.race and result.get("localnet", {}).get("competingWorkers") != 2):
        raise SystemExit(1)


if __name__ == "__main__":
    main()
