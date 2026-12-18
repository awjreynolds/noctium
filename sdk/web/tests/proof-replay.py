"""Serve static proof assets on loopback. Receive only the browser test verdict."""
import functools
import http.server
import json
import queue
import subprocess
import sys
import threading

from chrome_profile import chrome_profile

results = queue.Queue(maxsize=1)


class Handler(http.server.SimpleHTTPRequestHandler):
    def log_message(self, *_args):
        pass

    def do_POST(self):
        if (self.path != "/result" or self.headers.get("Origin") !=
                f"http://127.0.0.1:{self.server.server_port}"):
            self.send_error(403)
            return
        size = int(self.headers.get("Content-Length", "0"))
        if not 0 < size < 1024:
            self.send_error(400)
            return
        results.put_nowait(json.loads(self.rfile.read(size)))
        self.send_response(204)
        self.end_headers()


handler = functools.partial(Handler, directory=sys.argv[1])
with http.server.ThreadingHTTPServer(("127.0.0.1", 0), handler) as server:
    threading.Thread(target=server.serve_forever, daemon=True).start()
    try:
        with chrome_profile(prefix="noctium-proof-") as profile:
            browser = subprocess.Popen([
                sys.argv[2], "--headless", "--no-first-run", "--disable-background-networking",
                f"--user-data-dir={profile}", f"http://127.0.0.1:{server.server_port}/index.html",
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
print(json.dumps(result))
if result.get("passed") is not True:
    sys.exit(1)
