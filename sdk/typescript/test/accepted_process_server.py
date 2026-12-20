"""Keep one development provider across the accepted-call browser restart."""
import functools
import hashlib
import http.server
import secrets
import signal
import subprocess
import threading

import browser_process_driver as driver
from browser_process_server import Handler, Schedule, profile, require


def public_row(row):
    fields = ("event", "transactionId", "contractAddress", "blockHash", "extrinsicHash",
              "extrinsicIndex", "finalizedHash")
    return {**{k: row[k] for k in fields}, "height": str(row["height"]),
            "finalizedHeight": str(row["finalizedHeight"]),
            "contractStateSha256": hashlib.sha256(bytes(row["contractState"])).hexdigest()}


class AcceptedSchedule(Schedule):
    def __init__(self):
        super().__init__()
        self.before = []
        self.after = []

    def request(self, request):
        require(not self.reported and not self.failed)
        operation = request["operation"]
        if self.phase == "recover":
            require(operation == "chain.observe.v1")
        if operation not in ("chain.submit.v1", "chain.observe.v1"):
            return None
        digest = hashlib.sha256(bytes.fromhex(request["transaction"]["transaction"])).hexdigest()
        if operation == "chain.submit.v1":
            require(len(self.sent) < 3 and digest not in self.sent)
            require(not self.sent or self.sent[-1] in self.observed)
            self.sent.append(digest)
        elif self.phase == "recover":
            require(digest == self.sent[2])
        return digest

    def response(self, operation, digest, reply):
        super().response(operation, digest, reply)
        if operation == "chain.observe.v1" and reply.get("status") == "finalized":
            rows = self.before if self.phase == "write" else self.after
            require(len(rows) < 128)
            rows.append(public_row(reply["receipt"]))

    def result(self, body):
        require(not self.reported and not self.failed)
        if self.phase == "write":
            require(body.keys() == {"stage", "first", "second"} and body["stage"] == "durableAccepted")
            pair = body["first"]["finality"]
            rows = (pair["deployment"], pair["call"], body["second"])
            require(self.sent == [row["transactionId"] for row in rows])
            require(all(row in self.before for row in rows))
        else:
            require(body.keys() == {"passed", "writerLockAvailableOnRestart", "observed"})
            require(body["passed"] is True and body["writerLockAvailableOnRestart"] is True)
            require(len(self.after) == 2 and body["observed"] == self.after[0])
        self.reported = True
        self.results.put_nowait((self.phase, body))


def drive(chrome, origin, directory, schedule, wait_for_head):
    writer = recovery = None
    run_id = secrets.token_hex(16)
    try:
        writer = driver.launch(chrome, origin, directory, "write", run_id)
        marker = driver.receive(writer, schedule.results, "write")
        require(marker.get("stage") == "durableAccepted" and not schedule.failed)
        pid = writer.pid
        writer.kill()
        require(writer.wait(timeout=driver.EXIT_TIMEOUT) == -signal.SIGKILL)
        writer = None
        wait_for_head(marker["second"])
        schedule.transition()
        recovery = driver.launch(chrome, origin, directory, "recover", run_id)
        require(recovery.pid != pid)
        result = driver.receive(recovery, schedule.results, "recover")
        require(schedule.reported and not schedule.failed)
        return marker, result["observed"]
    finally:
        try:
            driver.stop(recovery)
        finally:
            driver.stop(writer)


def run(web, provider, endpoint, parameters, chrome, wait_for_head):
    handler = functools.partial(Handler, directory=str(web))
    with http.server.ThreadingHTTPServer(("127.0.0.1", 0), handler) as server:
        server.origin = f"http://127.0.0.1:{server.server_port}"
        server.schedule = schedule = AcceptedSchedule()
        with subprocess.Popen([provider, endpoint, parameters], stdin=subprocess.PIPE,
                              stdout=subprocess.PIPE, stderr=subprocess.DEVNULL) as process:
            server.provider = process
            thread = threading.Thread(target=server.serve_forever, daemon=True)
            thread.start()
            try:
                with profile(prefix="noctium-chrome-process-") as directory:
                    result = drive(chrome, server.origin, directory, schedule, wait_for_head)
            finally:
                server.shutdown()
                thread.join()
                if process.poll() is None:
                    process.terminate()
                    try:
                        process.wait(timeout=5)
                    except subprocess.TimeoutExpired:
                        process.kill()
        require(not schedule.failed)
        return result, schedule.after
