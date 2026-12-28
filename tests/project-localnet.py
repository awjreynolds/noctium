import json
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

from refused import refused

ROOT = Path(__file__).resolve().parents[1]
CLI = ROOT / ".lake/build/bin/noctium"
CASES = ROOT / "tests/guide-cases"


def lean(page):
    return (ROOT / f"docs/guide/{page}.md").read_text().split("```lean\n", 1)[1].split("```", 1)[0]


def first_case_lean(name):
    return (CASES / name).read_text().split("```lean\n", 1)[1].split("```", 1)[0]


def rows(text):
    return [json.loads(line.split(" ", 3)[3]) for line in text.splitlines()
            if line.startswith("ledger step ")]


def configure(project, contract, tests=None):
    project.mkdir()
    (project / "Contract.lean").write_text(contract)
    if tests is not None:
        (project / "Tests.lean").write_text(tests)
    subprocess.run([CLI, "authority", project, "locked"], check=True)


def run_case(work, name, contract, tests, operations, refusals):
    project = work / name
    configure(project, contract, tests)
    result = subprocess.run([CLI, "localnet", project, "--save-evidence"],
                            text=True, capture_output=True)
    output = result.stdout + result.stderr
    assert result.returncode == 0, output
    transcript = (project / "localnet.txt").read_text()
    assert transcript in result.stdout, output
    assert transcript.count("Deploy finalized ") == 1, transcript
    assert transcript.count("Call finalized ") == len(operations), transcript
    assert transcript.count("Recovered lost reply by observation without resubmission") == 1, transcript
    assert transcript.count("ledger step ") == len(operations) + len(refusals) + 1, transcript
    for index, operation in enumerate(operations, 1):
        pattern = rf"^call {index} {operation} provingMs=\d+ rows=[1-9]\d* k=\d+ fee=\d+ peakRssBytes=[1-9]\d*$"
        assert re.search(pattern, transcript, re.MULTILINE), transcript
        assert (project / "keys" / f"{name}.{operation}.verifier").stat().st_size > 0
    for step, message in refusals:
        line = f"call {step} refused locally before submission, expected refusal: {json.dumps(message)}"
        assert line in transcript, transcript
    assert "Wallet_nonce" not in output and "noctium/Wallet/nonce" not in output, output
    print(transcript, end="", flush=True)
    return transcript


scratch = ROOT / "build/experiments"
scratch.mkdir(parents=True, exist_ok=True)
with TemporaryDirectory(dir=scratch) as directory:
    work = Path(directory)
    registry = work / "registry"
    configure(registry, lean("calls"))
    rejected = subprocess.run([CLI, "localnet", registry], capture_output=True, text=True)
    assert refused(rejected) and "Registry" in rejected.stderr and "Token" in rejected.stderr, rejected
    assert "Deploy finalized" not in rejected.stdout + rejected.stderr, rejected
    print("PASS registry pair refused by name before tests or node startup", flush=True)

    vault = run_case(work, "Vault", first_case_lean("language.md"),
                     (CASES / "VaultTests.lean.in").read_text(),
                     ["deposit", "deposit"], [(3, "deposit exceeds the limit")])
    vault_owner = {"kind": "bytes", "values": [7] * 32}
    assert rows(vault) == [
        {"balances": [], "deposits": "0", "limit": "20", "seen": [], "total": "0"},
        {"balances": [[vault_owner, "12"]], "deposits": "1", "limit": "20",
         "seen": [[vault_owner, None]], "total": "12"},
        {"balances": [[vault_owner, "16"]], "deposits": "2", "limit": "20",
         "seen": [[vault_owner, None]], "total": "16"},
        {"balances": [[vault_owner, "16"]], "deposits": "2", "limit": "20",
         "seen": [[vault_owner, None]], "total": "16"},
    ], vault
    print("PASS guide Vault constructor, map, set, counter, two proofs and local refusal", flush=True)

    token = run_case(work, "Token", (ROOT / "tests/LocalnetToken/Contract.lean").read_text(),
                     (ROOT / "tests/LocalnetToken/Tests.lean").read_text(),
                     ["mint", "transfer"], [(3, "insufficient balance"), (4, "sender has no balance")])
    assert rows(token) == [
        {"balances": [], "cap": "100", "supply": "0"},
        {"balances": [["7", "100"]], "cap": "100", "supply": "100"},
        {"balances": [["7", "65"], ["8", "35"]], "cap": "100", "supply": "100"},
        {"balances": [["7", "65"], ["8", "35"]], "cap": "100", "supply": "100"},
        {"balances": [["7", "65"], ["8", "35"]], "cap": "100", "supply": "100"},
    ], token
    print("PASS Token mint, transfer, private state, refused overdraft and readback", flush=True)

    claims = work / "claims"
    configure(claims, lean("checks"), lean("testing"))
    result = subprocess.run([CLI, "localnet", claims, "--save-evidence"],
                            text=True, capture_output=True)
    output = result.stdout + result.stderr
    assert result.returncode == 0, output
    claim_text = (claims / "localnet.txt").read_text()
    assert (claims / "keys/Token.claim.verifier").stat().st_size > 0
    assert claim_text.count("Deploy finalized ") == 1 and claim_text.count("Call finalized ") == 2, claim_text
    assert claim_text.count("Recovered lost reply by observation without resubmission") == 1, claim_text
    for index in [2, 3, 4, 6]:
        assert f"call {index} refused locally before submission, expected refusal: \"" in claim_text, claim_text
    claim_first = {"balances": [["7", "12"]], "reserve": "88"}
    claim_last = {"balances": [["7", "12"], ["8", "88"]], "reserve": "0"}
    assert rows(claim_text) == [
        {"balances": [], "reserve": "100"},
        claim_first, claim_first, claim_first, claim_first, claim_last, claim_last,
    ], claim_text
    print(claim_text, end="", flush=True)
    print("PASS original six claims, exact ledger states, four local refusals and recovery", flush=True)

    unsupported = work / "unsupported"
    configure(unsupported, (CASES / "UnsupportedState.lean").read_text())
    refusal = subprocess.run([CLI, "localnet", unsupported], capture_output=True, text=True)
    message = refusal.stdout + refusal.stderr
    assert refused(refusal) and "localnet unsupported UnsupportedState" in message and "state history" in message, message
    assert "Deploy finalized" not in message, message
    print(message, end="", flush=True)
    print("PASS unsupported history state refused by name before deployment", flush=True)
