import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

from refused import refused

root = Path(__file__).resolve().parents[1]
installed = len(sys.argv) == 2
cli = Path(sys.argv[1]).resolve() if installed else root / ".lake/build/bin/noctium"
scratch = root / "build/experiments"
scratch.mkdir(parents=True, exist_ok=True)


def block(page, kind):
    text = (root / f"docs/guide/{page}.md").read_text()
    return re.search(rf"^```{kind}\n(.*?)^```$", text, re.M | re.S)[1]


def run(*args, refusal=None):
    command = [cli, *args]
    env = os.environ.copy()
    if installed:
        env = {"HOME": str(home), "PATH": "/usr/bin:/bin", "TMPDIR": str(home)}
        command = ["/usr/bin/sandbox-exec", "-p", "(version 1)(allow default)(deny network*)", *command]
    result = subprocess.run(command, cwd=home if installed else root, env=env, capture_output=True, text=True)
    log = result.stdout + result.stderr
    if refusal:
        assert refused(result) and refusal in log, (refusal, log)
        print("PASS refused", refusal, flush=True)
    else:
        assert result.returncode == 0, log
    return log


if not installed:
    subprocess.run(["lake", "build", "Noctium.Verification.Payout"], cwd=root, check=True)

with tempfile.TemporaryDirectory(dir=scratch, prefix="review-") as folder:
    home = Path(folder)
    project = home / "Faucet"
    pack = home / "Review"
    run("new", project)
    source = block("proof", "lean import") + block("checks", "lean") + "\n" + block("proof", "lean append")
    (project / "Contract.lean").write_text(source)
    anchor = "def tests : List Test := [\n"
    (project / "Tests.lean").write_text(block("testing", "lean").replace(anchor, anchor + block("testing", "lean replace")))
    secret = "PRIVATE-PLANTED-166"
    brief = json.loads(block("audit", "json"))
    (project / "Brief.json").write_text(json.dumps({**brief, "wallet": secret}))
    (project / "keys").mkdir()
    for path in ["openings.json", "wallet", "Private.lean", "keys/Token.claim.prover", "keys/Other.verifier"]:
        (project / path).write_text(secret)
    key = project / "keys/Token.claim.verifier"
    key.write_text("digest fixture only")
    rows = f"Deploy finalized height=1 transactionId={'a'*64}\nCall finalized height=2 transactionId={'b'*64}\n"
    (project / "localnet.txt").write_text(rows + f'ledger step 1 {{"value":"{secret}"}}\n'
                                        f'call 2 refused locally before submission, expected refusal: "{secret}"\n')
    args = ["report", project, "--pack", pack, "--public", "Contract.lean", "Tests.lean"]
    if not installed:
        run(*args, "../Outside.lean", refusal="invalid public Lean source")
        (project / "Leak.lean").symlink_to(project / "wallet")
        run(*args, "Leak.lean", refusal="expected regular public file")
    log = run(*args)
    assert "Token.claim compiled replay: 4 accepted, 3 refused by the circuit, 1 refused before the circuit" in log, log
    assert not any(p.is_symlink() or (p.is_file() and secret.encode() in p.read_bytes()) for p in pack.rglob("*"))
    assert (pack / "localnet.txt").read_text() == rows
    assert list((pack / "keys").iterdir()) == [pack / "keys" / key.name]
    assert not (pack / ".lake").exists()
    report = pack / "report.json"
    data = json.loads(report.read_text())
    assert data["contractBrief"] == brief
    assert data["suite"]["calls"] == 7 and data["suite"]["refusedBeforeCircuit"] == 1
    op = data["operations"]["Token.claim"]
    assert "coverage" not in op and op["compiled"] == {"accepted": 4, "refused": 3, "refusedBeforeCircuit": 1}
    rule = "functional payout for Token.claim.policy"
    assert op["policyDescriptions"][rule] == "Accepted payout postcondition. Progress for the sample claim only."
    assert "Contract.allClaims" in data["theoremAxioms"]
    payout = data["theoremStatements"]["Contract.payout"]
    assert payout == {"module": "Contract", "statement": "Token.claim.obligation",
                      "registration": "registered for Token.claim (functional)"}, payout
    assert "Contract.payout (module Contract): registered for Token.claim (functional)" in log
    assert data["theoremStatements"]["Contract.allClaims"]["registration"] == "not registered"
    print("PASS Faucet payout, 4 accepted, 3 refused by the circuit, 1 refused before the circuit, planted secrets excluded, receipt and key fixtures only", flush=True)
    shutil.rmtree(project)
    check = ["report", pack, "--check", report]
    assert "Verification report matches local evidence." in run(*check)
    print("PASS offline comparison after removing original project", flush=True)
    for name, changed, reason in [
        ("Contract.lean", source + "\n", "packFiles.Contract.lean"),
        ("localnet.txt", rows.replace("height=2", "height=3"), "packFiles.localnet.txt"),
        ("keys/" + key.name, "different", "packFiles.keys/Token.claim.verifier"),
    ]:
        path = pack / name
        prior = path.read_bytes()
        path.write_text(changed)
        run(*check, refusal="mismatch: report." + reason)
        path.write_bytes(prior)
    for name in ["deployment.json", "AUDIT.md", "keys/Token.refund.verifier", "More.lean"]:
        (pack / name).write_text("added")
        run(*check, refusal="mismatch: report.packFiles." + name)
        (pack / name).unlink()
    for field, name, changed in [("policyDescriptions", rule, "Different rule."), ("compiled", "accepted", 5)]:
        prior = op[field][name]
        op[field][name] = changed
        report.write_text(json.dumps(data))
        run(*check, refusal=f"mismatch: report.operations.Token.claim.{field}.{name}")
        op[field][name] = prior
    report.write_text(json.dumps(data))
    assert "Verification report matches local evidence." in run(*check)
    print("PASS restored handoff", flush=True)
