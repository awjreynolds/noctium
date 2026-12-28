"""Live recovery run on the persistent local network. It starts with a finished smoke run.

The local relay logs every submission that it forwards, by the digest of the transaction.

Run it after scripts/persistent-local-smoke.sh with the same HOME and PATH.
"""

from collections import Counter
import hashlib
import json
import os
from pathlib import Path
import pty
import re
import signal
import subprocess
import sys
from threading import Thread
import time
from urllib.request import Request, urlopen

ROOT = Path(__file__).resolve().parents[1]
PROJECT = ROOT / "tests/LocalnetToken"
RPC = "http://127.0.0.1:9944"
NODE = "noctium-local-node"
RELAY = "noctium-local-relay"
PROMPT = b"Type yes to send this transaction: "


def rpc(method, *params):
    body = json.dumps({"jsonrpc": "2.0", "id": 1, "method": method, "params": params}).encode()
    request = Request(RPC, body, {"Content-Type": "application/json"})
    with urlopen(request, timeout=10) as reply:
        return json.load(reply)["result"]


def processes():
    rows = subprocess.check_output(["ps", "-Ao", "pid=,ppid=,comm="], text=True).splitlines()
    return [(int(pid), int(parent), name) for pid, parent, name in (row.split(None, 2) for row in rows)]


def native_client(root):
    family = {root}
    rows = processes()
    while grown := {pid for pid, parent, _ in rows if parent in family} - family:
        family |= grown
    return next((pid for pid, _, name in rows if pid in family and name.endswith("native_client")), None)


def saved(session):
    state = json.loads((session / "state.json").read_bytes())
    return state["project"]["record"]["pending"], state["attempts"]


def digest(attempt):
    """Return the digest of the exact transaction bytes that one attempt may submit."""
    record = json.loads(bytes(attempt["bytes"]))
    return hashlib.sha256(bytes(record["bound"]["transaction"])).hexdigest()


def forwarded():
    log = subprocess.run(["docker", "logs", RELAY], check=True, capture_output=True, text=True)
    rows = [json.loads(line) for line in log.stdout.splitlines()]
    return [row["forwarded"] for row in rows if "forwarded" in row]


def check_dispatches(trace, expected):
    """Refuse a trace that lacks an expected transaction, repeats one or holds another one."""
    seen = Counter(trace)
    for name, wanted in expected.items():
        if seen[wanted] != 1:
            raise SystemExit(f"the relay forwarded the {name} {seen[wanted]} times")
    if unknown := seen.keys() - expected.values():
        raise SystemExit(f"the relay forwarded unknown transactions {sorted(unknown)}")


def noctium(*words, inputs=None, sent=None, dispatched=None):
    """Run one command on a terminal, approve it and run sent after the relay forwarded it."""
    print("$ noctium", *words, inputs or "", flush=True)
    source, sink = os.pipe()
    os.write(sink, json.dumps(inputs or {}).encode())
    os.close(sink)
    child, terminal = pty.fork()
    if child == 0:
        os.chdir(PROJECT)
        os.dup2(source, 3)
        os.set_inheritable(3, True)
        os.execvp("noctium", ["noctium", *words])
    os.close(source)
    output = b""
    answered = False
    seen = []
    watcher = None
    while True:
        try:
            part = os.read(terminal, 4096)
        except OSError:
            break
        if not part:
            break
        output += part
        if PROMPT in output and not answered:
            answered = True
            os.write(terminal, b"yes\n")
            if sent:
                watcher = Thread(target=lambda: seen.append(sent(child)))
                watcher.start()
    os.close(terminal)
    code = os.waitstatus_to_exitcode(os.waitpid(child, 0)[1])
    text = output.decode().replace("\r", "")
    print(text, f"[exit {code}]", sep="", flush=True)
    if watcher:
        watcher.join()
    if sent and not seen:
        raise SystemExit("the planned fault did not happen")
    if dispatched is not None:
        dispatched.extend(seen)
    return code, text


def when_forwarded(session, action):
    def wait(child):
        for _ in range(1500):
            pending, attempts = saved(session)
            if pending and digest(attempts[pending["attempt"]]) in forwarded():
                action(child, pending["transaction"])
                return digest(attempts[pending["attempt"]])
            time.sleep(0.02)
        raise SystemExit("the relay forwarded no submission of the open attempt")
    return wait


def settle(address, expected):
    for _ in range(6):
        code, text = noctium("read")
        if code == 0:
            if expected not in text:
                raise SystemExit(f"expected {expected}")
            return "finalized"
        if "Transaction rejected." in text:
            return "rejected"
        if "Unsettled attempt" not in text:
            raise SystemExit("unexpected recovery result")
    raise SystemExit(f"the attempt on {address} stays unsettled")


def carried(address):
    head = int(rpc("chain_getHeader", rpc("chain_getFinalizedHead"))["number"], 16)
    count = 0
    for height in range(1, head + 1):
        block = rpc("chain_getBlock", rpc("chain_getBlockHash", height))["block"]
        count += sum(address in extrinsic for extrinsic in block["extrinsics"])
    return count


def refused_calls():
    for changed, message in (({"amount": "66"}, "insufficient balance"),
                             ({"sender": "9"}, "sender has no balance"),
                             ({"sequence": "9"}, "token sequence must advance")):
        transfer = {"sender": "7", "recipient": "8", "amount": "1", "sequence": "3"} | changed
        code, text = noctium("call", "transfer", inputs=transfer)
        if code == 0 or text != message + "\n":
            raise SystemExit(f"expected the refusal {message}")


def client_killed(session, address, expected):
    def kill(child, transaction):
        pid = native_client(child)
        if pid is None:
            raise SystemExit("no native client runs")
        os.kill(pid, signal.SIGKILL)
        print(f"killed the client {pid} after the relay forwarded {transaction}", flush=True)
    transfer = {"sender": "8", "recipient": "7", "amount": "5", "sequence": "3"}
    dispatched = []
    code, _ = noctium("call", "transfer", inputs=transfer, sent=when_forwarded(session, kill),
                      dispatched=dispatched)
    [expected["call of the killed client"]] = dispatched
    if code == 0:
        raise SystemExit("the killed call reported success")
    refused, text = noctium("call", "transfer", inputs=transfer)
    if refused == 0 or "Unsettled attempt" not in text:
        raise SystemExit("a second call was not refused")
    if settle(address, 'balances [["7","70"],["8","30"]]') != "finalized":
        raise SystemExit("the sent call did not finalize")


def node_killed(session, address, expected, trace):
    def kill(_, transaction):
        subprocess.run(["docker", "kill", NODE], check=True, stdout=subprocess.DEVNULL)
        print(f"killed the node after the relay forwarded {transaction}", flush=True)
    transfer = {"sender": "8", "recipient": "7", "amount": "10", "sequence": "4"}
    dispatched = []
    code, _ = noctium("call", "transfer", inputs=transfer, sent=when_forwarded(session, kill),
                      dispatched=dispatched)
    [expected["call on the killed node"]] = dispatched
    if code == 0:
        raise SystemExit("the call reported success on a dead node")
    noctium("node", "status")
    if noctium("read")[0] == 0:
        raise SystemExit("a read succeeded on a dead node")
    trace.extend(forwarded())
    if noctium("node", "start")[0]:
        raise SystemExit("the node did not start again")
    if settle(address, 'balances [["7","80"],["8","20"]]') == "finalized":
        return
    code, text = noctium("call", "transfer", inputs=transfer)
    if code or 'balances [["7","80"],["8","20"]]' not in text:
        raise SystemExit("the call after the rejected one failed")
    attempts = saved(session)[1].values()
    [expected["call after the rejection"]] = {
        digest(row) for row in attempts if row["phase"] == "Committed"
    } - {digest(row) for row in attempts if digest(row) in trace} - expected["earlier"]


def smoke_session():
    program = ("const { sessionDirectory } = await import(process.argv[1]); "
               "console.log(sessionDirectory(process.argv[2]))")
    command = ["node", "--input-type=module", "-e", program, str(ROOT / "sdk/node/project.mjs"), str(PROJECT)]
    return Path(subprocess.check_output(command, text=True).strip())


def main():
    session = smoke_session()
    if noctium("node", "start")[0]:
        raise SystemExit("the node did not start")
    code, text = noctium("read")
    if code or 'balances [["7","65"],["8","35"]]' not in text:
        raise SystemExit("start with a finished smoke run")
    address = re.search("^address ([0-9a-f]{64})$", text, re.MULTILINE)[1]
    expected = {"earlier": {digest(row) for row in saved(session)[1].values()}}
    trace = []
    refused_calls()
    client_killed(session, address, expected)
    node_killed(session, address, expected, trace)
    trace.extend(forwarded())
    del expected["earlier"]
    for name, wanted in expected.items():
        print(f"forwarded {trace.count(wanted)} time: {name}, transaction bytes {wanted}")
    check_dispatches(trace, expected)
    accepted = [row for row in saved(session)[1].values() if row["phase"] == "Committed"]
    found = carried(address)
    print(f"finalized calls of the contract {found}, committed attempts with the deployment {len(accepted)}")
    if (found, len(accepted)) != (4, 5):
        raise SystemExit("unexpected finalized calls or committed attempts")
    return noctium("node", "stop")[0]


if __name__ == "__main__":
    sys.exit(main())
