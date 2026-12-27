import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
CLI = ROOT / ".lake/build/bin/noctium"


def lean(page):
    return (ROOT / f"docs/guide/{page}.md").read_text().split("```lean\n")[1].split("```")[0]


scratch = ROOT / "build/experiments"
scratch.mkdir(parents=True, exist_ok=True)
with TemporaryDirectory(dir=scratch) as directory:
    project = Path(directory)
    contract = project / "Contract.lean"
    contract.write_text(lean("calls"))
    subprocess.run([CLI, "authority", project, "locked"], check=True)
    command = [CLI, "localnet", project, "--save-evidence"]
    rejected = subprocess.run(command, capture_output=True, text=True)
    assert rejected.returncode and "Registry" in rejected.stderr and "Token" in rejected.stderr, rejected
    print("PASS registry pair refused by name before tests or node startup", flush=True)
    contract.write_text(lean("checks"))
    (project / "Tests.lean").write_text(lean("testing"))
    subprocess.run(command, check=True)
    text = (project / "localnet.txt").read_text()
    assert (project / "keys/Token.claim.verifier").stat().st_size > 0
    assert text.count("Deploy finalized") == 1 and text.count("Call finalized") == 2
    assert text.count("Recovered lost reply by observation without resubmission") == 1
    for index in [2, 3, 4, 6]:
        assert f"call {index} refused locally before submission" in text
    states = [json.loads(line.split(" ", 3)[3]) for line in text.splitlines() if line.startswith("ledger step ")]
    first = dict(reserve="88", balances=[["7", "12"]])
    last = dict(reserve="0", balances=[["7", "12"], ["8", "88"]])
    assert states == [dict(reserve="100", balances=[])] + [first] * 4 + [last] * 2
    print("PASS Token.claim deployment, two proved calls, four local refusals, recovery and seven ledger reads")
