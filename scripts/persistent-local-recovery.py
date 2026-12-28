"""Live recovery run on the persistent local network. It starts with a finished smoke run.

Run it after scripts/persistent-local-smoke.sh with the same HOME and PATH.
"""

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
    pending = state["project"]["record"]["pending"]
    return pending, {name: row["phase"] for name, row in state["attempts"].items()}


def noctium(*words, inputs=None, sent=None):
    """Run one command on a terminal, approve it and call sent once the journal says Submitted."""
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
    return code, text


def when_submitted(session, action):
    def wait(child):
        for _ in range(1500):
            pending, phases = saved(session)
            if pending and phases[pending["attempt"]] in ("Submitted", "Uncertain"):
                time.sleep(0.5)
                action(child, pending["transaction"])
                return
            time.sleep(0.02)
        raise SystemExit("no attempt became Submitted")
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


def client_killed(session, address):
    def kill(child, transaction):
        pid = native_client(child)
        if pid is None:
            raise SystemExit("no native client runs")
        os.kill(pid, signal.SIGKILL)
        print(f"killed the client {pid} after it sent {transaction}", flush=True)
    transfer = {"sender": "8", "recipient": "7", "amount": "5", "sequence": "3"}
    code, _ = noctium("call", "transfer", inputs=transfer, sent=when_submitted(session, kill))
    if code == 0:
        raise SystemExit("the killed call reported success")
    refused, text = noctium("call", "transfer", inputs=transfer)
    if refused == 0 or "Unsettled attempt" not in text:
        raise SystemExit("a second call was not refused")
    if settle(address, 'balances [["7","70"],["8","30"]]') != "finalized":
        raise SystemExit("the sent call did not finalize")


def node_killed(session, address):
    def kill(_, transaction):
        subprocess.run(["docker", "kill", NODE], check=True, stdout=subprocess.DEVNULL)
        print(f"killed the node after the client sent {transaction}", flush=True)
    transfer = {"sender": "8", "recipient": "7", "amount": "10", "sequence": "4"}
    code, _ = noctium("call", "transfer", inputs=transfer, sent=when_submitted(session, kill))
    if code == 0:
        raise SystemExit("the call reported success on a dead node")
    noctium("node", "status")
    refused, _ = noctium("read")
    if refused == 0:
        raise SystemExit("a read succeeded on a dead node")
    if noctium("node", "start")[0]:
        raise SystemExit("the node did not start again")
    if settle(address, 'balances [["7","80"],["8","20"]]') == "finalized":
        return
    code, text = noctium("call", "transfer", inputs=transfer)
    if code or 'balances [["7","80"],["8","20"]]' not in text:
        raise SystemExit("the call after the rejected one failed")


def main():
    [session] = [path for path in (Path.home() / ".noctium/projects").iterdir() if path.is_dir()]
    if noctium("node", "start")[0]:
        raise SystemExit("the node did not start")
    code, text = noctium("read")
    if code or 'balances [["7","65"],["8","35"]]' not in text:
        raise SystemExit("start with a finished smoke run")
    address = re.search("^address ([0-9a-f]{64})$", text, re.MULTILINE)[1]
    refused_calls()
    client_killed(session, address)
    node_killed(session, address)
    accepted = [name for name, phase in saved(session)[1].items() if phase == "Committed"]
    found = carried(address)
    print(f"finalized calls of the contract {found}, committed attempts with the deployment {len(accepted)}")
    if (found, len(accepted)) != (4, 5):
        raise SystemExit("a transaction was sent twice or lost")
    return noctium("node", "stop")[0]


if __name__ == "__main__":
    sys.exit(main())
