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


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(dir=ROOT / "build/experiments") as directory:
        exercise(Path(directory))
