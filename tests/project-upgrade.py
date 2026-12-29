import json
import os
from pathlib import Path
import pty
import shutil
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
CLI = ROOT / ".lake/build/bin/noctium"
EXAMPLE = ROOT / "tests/LocalnetToken"
OWNER = ["--authority", "1", "dev-owner"]


def run(folder, *args, expect, inputs=None, refusal=False):
    master, terminal = pty.openpty()
    try:
        command = [CLI, *args]
        if inputs is not None:
            command = ["sh", "-c", 'exec 3<&0; exec 0<&"$1"; shift; exec "$@"', str(CLI), str(terminal), *command]
        process = subprocess.Popen(command, cwd=folder, pass_fds=(terminal,),
                                   stdin=subprocess.PIPE if inputs is not None else terminal,
                                   stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        os.write(master, b"yes\n")
        data = None if inputs is None else json.dumps(inputs).encode()
        output = process.communicate(data)[0].decode()
    finally:
        os.close(master)
        os.close(terminal)
    assert process.returncode == int(refusal), f"{args[0]} exited {process.returncode}"
    for phrase in expect:
        assert phrase in output, f"{args[0]} missing {phrase}"
    print(args[0], *expect, flush=True)


COIN = """import Noctium.Frontend

open scoped Noctium

noctium_circuit coinInputs where
  public domain : Bytes32
end

noctium_contract Treasury where
  cell recorded : UInt 128
  entry deposit uses coinInputs where
    readSelf as own
    mintUnshielded(domain, 17)
    claimUnshieldedCoinSpend(persistentHashVector32([
      bytes32("midnight:derive_token"), domain, own]), 17, true, true, own)
    incUnshieldedInputs(persistentHashVector32([
      bytes32("midnight:derive_token"), domain, own]), 17, true)
  end
  entry spend uses coinInputs where
    readSelf as own
    tokenBalance(persistentHashVector32([
      bytes32("midnight:derive_token"), domain, own]), true) as before
    assert eq(before, 17), "spend requires the existing 17 coins"
    incUnshieldedOutputs(persistentHashVector32([
      bytes32("midnight:derive_token"), domain, own]), 7, true)
    claimUnshieldedCoinSpend(persistentHashVector32([
      bytes32("midnight:derive_token"), domain, own]), 7, true, true, own)
    incUnshieldedInputs(persistentHashVector32([
      bytes32("midnight:derive_token"), domain, own]), 7, true)
  end
  entry inspect uses coinInputs where
    readSelf as own
    tokenBalance(persistentHashVector32([
      bytes32("midnight:derive_token"), domain, own]), true) as held
    write recorded := held
  end
end
"""
NEXT_COIN = COIN.replace("    write recorded", '    assert eq(held, 17), "expected 17 coins"\n    write recorded')


def coin_movement(work):
    project = work / "treasury"
    project.mkdir()
    source = project / "Contract.lean"
    source.write_text(COIN)
    domain = {"domain": {"kind": "bytes", "values": list(range(1, 33))}}
    run(project, "deploy", *OWNER, inputs={}, expect=["at counter 0", 'recorded "0"'])
    run(project, "call", "deposit", inputs=domain, expect=['recorded "0"'])
    run(project, "call", "inspect", inputs=domain, expect=['recorded "17"'])
    source.write_text(NEXT_COIN)
    run(project, "upgrade", *OWNER, expect=["inspect ", "at counter 1", 'recorded "17"'])
    run(project, "call", "spend", inputs=domain, expect=['recorded "17"'])
    run(project, "call", "inspect", inputs=domain, expect=['recorded "17"'])


def exercise(work):
    project = work / "project"
    pack = work / "review"
    project.mkdir()
    source = project / "Contract.lean"
    original = (EXAMPLE / "Contract.lean").read_text()
    source.write_text(original)
    shutil.copyfile(EXAMPLE / "Tests.lean", project / "Tests.lean")
    fields = json.loads((ROOT / "scripts/Brief.json").read_text())
    (project / "Brief.json").write_text(json.dumps(dict.fromkeys(fields, "Local development upgrade test only.")))
    run(project, "deploy", *OWNER, inputs={"cap_": "100", "Wallet_nonce": "0"}, expect=["at counter 0", "supply \"0\""])
    run(project, "call", "mint", inputs={"recipient": "7", "amount": "100", "sequence": "1"},
        expect=['balances [["7","100"]]'])
    run(ROOT, "report", project, "--pack", pack, "--public", "Contract.lean", "Tests.lean", expect=["pack files:"])
    check = ["report", pack, "--check", pack / "report.json"]
    run(ROOT, *check, expect=["Operations, authority and counter match finalized local block"])
    changed = original.replace("    read cap as maximum", '    assert boolNot(eq(amount, uint(0))), "positive mint"\n    read cap as maximum')
    changed = changed.replace("    member balances[sender]", '    assert boolNot(eq(amount, uint(0))), "positive transfer"\n    member balances[sender]')
    source.write_text(changed)
    run(project, "upgrade", *OWNER, expect=["mint ", "transfer ", "at counter 1", 'balances [["7","100"]]'])
    run(ROOT, *check, expect=["Operations changed outside this revision"], refusal=True)
    move = {"sender": "7", "recipient": "8", "amount": "35", "sequence": "2"}
    run(project, "call", "transfer", inputs={**move, "amount": "0"}, expect=["positive transfer"], refusal=True)
    run(project, "call", "transfer", inputs=move, expect=['balances [["7","65"],["8","35"]]'])
    source.write_text(original)
    run(project, "upgrade", *OWNER, expect=["at counter 2", 'balances [["7","65"],["8","35"]]'])
    run(ROOT, *check, expect=["Counter changed outside this revision"], refusal=True)
    run(project, "call", "transfer", inputs={**move, "sequence": "3"}, expect=['balances [["7","30"],["8","70"]]'])
    run(project, "upgrade", *OWNER, expect=["Nothing to change"], refusal=True)


def scratch(root):
    parent = root / "build/experiments"
    parent.mkdir(parents=True, exist_ok=True)
    return tempfile.TemporaryDirectory(dir=parent)


if __name__ == "__main__":
    with scratch(ROOT) as directory:
        coin_movement(Path(directory))
        exercise(Path(directory))
