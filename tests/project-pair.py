import copy
import hashlib
import json
import os
import re
import runpy
import shutil
import subprocess
import tempfile
import time
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

from refused import refused

ROOT = Path(__file__).resolve().parents[1]
CLI = ROOT / ".lake/build/bin/noctium"
WORKERS = 4
CLAIM = "RealCallsSubsetCheckFailure"
CIRCUIT = "circuit assertion"
ORDERS = {
    **dict.fromkeys(("missing", "address", "selector", "amount", "direction", "opening"), CLAIM),
    "duplicate": "ClaimedCallsUniquenessFailure",
    **dict.fromkeys(("balance", "parent"), CIRCUIT)}
ORDERS = {label: f"accepted, {verdict}, accepted" for label, verdict in ORDERS.items()} | {
    "shopping": f"accepted, {CLAIM}, refused before the circuit, accepted, accepted",
    "two deployments": "accepted, accepted", "late clock": "accepted, accepted", "two claims": CLAIM,
    "single call": "accepted, accepted"} | dict.fromkeys(
        ("exact amount", "hashed amount", "no amount", "no clock", "clock", "wide amount", "chosen coins",
         "other stop", "other entry"), "accepted")
FAULTS = {
    "credit without a claim": "pair 2: Vault.silent made no contract call claim",
    "credit alone": "pair 2: Vault.silent made no contract call claim",
    "other child refused": "pair 2: the refused Token.transfer is not the call that "
                           "Vault.deposit claims: opening, arguments",
    "wide amount refused": "pair 1: pair refusal mismatch: expected unmatched claim: arguments, "
                           "actual accepted",
    "chosen coins refused": "pair 1: pair refusal mismatch: expected unmatched claim: address, "
                            "actual accepted",
    "wrong opening hides a gift": "pair 2: pair refusal mismatch: expected unmatched claim: "
                                  "arguments, actual unmatched claim: opening"}
FREE = {
    ("missing", 0): {"addresses"}, ("single call", 0): {"addresses"}, ("duplicate", 1): {"opening"},
    ("balance", 1): set(),
    ("parent", 1): {"left/blockTimeSeconds", "left/inputs/amount", "left/inputs/opening"},
    ("shopping", 0): {"left/uncheckedWallet"}, ("shopping", 3): {"left/uncheckedWallet"},
    ("shopping", 2): {"left/uncheckedWallet", "expected"}}
COUNT_NAMES = ("refusedByLedger", "valid", "withoutCall", "notTried")
ARGUMENTS, DIRECT = "child arguments from the changed claim", "child without the parent"
ADDRESS, TIME = "child address from the changed claim", "block time"
COUNTS = {
    "exact amount": ((41, 25, 0, 0), {ARGUMENTS: (15, 15), DIRECT: (1, 1)}),
    "wide amount": ((46, 30, 0, 0), {ARGUMENTS: (20, 20), DIRECT: (1, 1)}),
    "chosen coins": ((58, 45, 0, 0), {ADDRESS: (2, 2), ARGUMENTS: (26, 26), DIRECT: (1, 1)}),
    "no amount": ((53, 40, 5, 0), {ADDRESS: (2, 2), ARGUMENTS: (21, 21), DIRECT: (1, 1)}),
    "no clock": ((58, 44, 0, 1), {ADDRESS: (2, 2), ARGUMENTS: (26, 26), DIRECT: (1, 1)}),
    "clock": ((58, 48, 0, 0), {TIME: (4, 3), ADDRESS: (2, 2), ARGUMENTS: (26, 26), DIRECT: (1, 1)}),
    "other stop": ((42, 33, 0, 1), {ARGUMENTS: (15, 15), DIRECT: (1, 1)}),
    "other entry": ((43, 32, 0, 1), {ARGUMENTS: (15, 15), DIRECT: (1, 1)}),
    "late clock": ((97, 69, 0, 0), {TIME: (4, 4), ARGUMENTS: (35, 35), DIRECT: (2, 2)})}
OTHER_STOP = ("parent.lot and child.lot (not judged: the source and the compiled call stop for different "
              "reasons or at different places)")
OTHER_ENTRY = "child calls left out: 1 (the claim names another entry): parent.rented"
WITHDRAWAL = {"calls": 1, "tried": 2325, "refused": 2285}
SECRETS = {"left": ("opening", "secret"), "right": ("secret", "sender", "receiver", "amount")}


def forms(value):
    if isinstance(value, dict):
        raw = list(map(int, value["values"]))
        return [bytes(raw).hex(), json.dumps(raw), json.dumps(raw, separators=(",", ":")),
                ", ".join(map(str, raw[:4]))]
    return [value] if isinstance(value, str) and len(value) >= 8 else []


def redacted(text, rows):
    for row in rows:
        for side, names in SECRETS.items():
            inputs = row.get(side, {}).get("inputs", {})
            for name in names:
                if any(form in text for form in forms(inputs.get(name))):
                    raise AssertionError(f"private input {side} {name} reached the output")


def run(*args, trace=None, reject=None, env=None, private=None):
    text = json.dumps(trace) if trace is not None else None
    result = subprocess.run(args, env=env, input=text, capture_output=True, text=True, cwd=ROOT)
    output = result.stdout + result.stderr
    if private:
        redacted(output, private)
    if reject is None:
        assert result.returncode == 0, output[-1500:]
    else:
        assert refused(result) and reject in output, (reject, result.returncode, output[-1500:])
    return result


def fixtures(directory, runner):
    bundles = {}
    for name in ("PairContracts", "PairFaults", "PairFeatures", "PairStops"):
        bundles[name] = Path(directory) / name
        run(CLI, "compile", f"tests/{name}.lean", "--output", bundles[name])
        module = Path(directory) / f"tests/{name}.olean"
        module.parent.mkdir(exist_ok=True)
        run("lake", "env", "lean", "-o", module, f"tests/{name}.lean")
    search = run("lake", "env", "printenv", "LEAN_PATH").stdout.strip()
    env = dict(os.environ, LEAN_PATH=str(directory) + os.pathsep + search)
    rows = run("lean", "--run", "tests/PairReplay.lean", runner, env=env).stdout.splitlines()
    traces = {row["label"]: row["trace"] for row in map(json.loads, rows)}
    assert traces.keys() == ORDERS.keys() | FAULTS.keys()
    return bundles, traces


def changed_again(value):
    if isinstance(value, bool):
        return not value
    if isinstance(value, int):
        return value + 1 if value < 255 else value - 1
    if isinstance(value, str):
        return str(int(value) + 1) if value.isdigit() else value + "x"
    return "0"


def edits(node, path=()):
    """Every change, removal and addition of a field or list entry, with its place."""
    if isinstance(node, dict):
        yield (*path, "*"), lambda parent: parent.update(extra="0")
        for key in node:
            yield (*path, key), lambda parent, key=key: parent.pop(key)
            yield from edits(node[key], (*path, key))
    elif isinstance(node, list):
        yield (*path, "+"), lambda parent: parent.append(copy.deepcopy(parent[-1]) if parent else "0")
        if node:
            yield (*path, "-"), lambda parent: parent.pop()
        for index, child in enumerate(node[:2]):
            yield from edits(child, (*path, index))
    else:
        yield path, None


def steps(trace):
    return [row for row in trace if "pair" in row]


def without_changes(row):
    return {key: without_changes(value) if key in ("left", "right") else value
            for key, value in row.items() if key != "changes"}


def corrupted(rows, path, edit):
    rows = copy.deepcopy(rows)
    parent = rows[-1]
    for key in path[:-1]:
        parent = parent[key]
    if edit is None:
        parent[path[-1]] = changed_again(parent[path[-1]])
    else:
        edit(parent)
    return rows


def sweep(pool, runner, bundle, trace, index):
    """Try each edit of one step after an unchanged beginning. Return the places that nobody checks."""
    end = trace.index(steps(trace)[index]) + 1
    rows = [without_changes(row) for row in trace[:end]]

    def order(rows):
        result = subprocess.run([runner, "replay-pairs", bundle], input=json.dumps(rows), cwd=ROOT,
                                capture_output=True, text=True)
        assert result.returncode in (0, 1), result.stdout
        return [line for line in result.stdout.splitlines() if "steps in order" in line]

    baseline = order(rows)
    assert baseline, "the unchanged step does not replay"
    tries = list(edits(rows[-1]))
    kept = pool.map(lambda entry: order(corrupted(rows, *entry)) == baseline, tries)
    survivors = {"/".join(str(part) for part in path if not isinstance(part, int) and part not in "+-")
                 for (path, _), survives in zip(tries, kept, strict=True) if survives}
    return survivors, len(tries)


def false_sources(pool, runner, bundle, trace):
    """Every false verdict or result of a changed source run must fail, beside a pair and in one call."""
    end = trace.index(steps(trace)[0]) + 1
    trace = trace[:end]
    step = trace[-1]
    tries = []
    for path in (("left", "changes"), ("right", "changes"), ("changes",)):
        rows = step
        for key in path:
            rows = rows[key]
        for refused in (True, False):
            for index, row in enumerate(rows):
                place = (*path, index)
                if path == ("changes",):
                    if "left" not in row or "seconds" in row:
                        continue
                    row, place = row["left"], (*place, "left")
                if row["refused"] is refused:
                    break
            tries.append((*place, "refused"))
            tries += [(*place, kind, field) for kind in ("after", "outputs") for field in row[kind]
                      if not refused]

    def refuses(path):
        rows = copy.deepcopy(trace)
        node = rows[-1]
        for key in path[:-1]:
            node = node[key]
        value = node[path[-1]]
        node[path[-1]] = [] if isinstance(value, list) and value else changed_again(value)
        run(runner, "replay-pairs", bundle, trace=rows, reject="", private=steps(rows))

    list(pool.map(refuses, tries))
    return len(tries)


def summary(result):
    operations = json.loads(result.stderr)["operations"]
    return {name: row["changed"] for name, row in operations.items() if "changed" in row}


def check_counts(results):
    """The counts that a change of the counting code would move, one trace for each."""
    found = {label: next(iter(summary(results[label]).values())) for label in COUNTS}
    measured = {}
    for label in COUNTS:
        row = found[label]
        conditions = {name: (item["tried"], item["valid"]) for name, item in row["conditions"].items()}
        counts = tuple(row[name] for name in COUNT_NAMES)
        measured[label] = (counts, conditions)
    assert measured == COUNTS, measured
    names = found["chosen coins"]["otherValidPairs"]
    assert "parent.target and child address" in names, names
    assert found["wide amount"]["sameClaimOtherBook"] == ["parent.amount"]
    assert found["exact amount"]["sameClaimOtherBook"] == []
    assert OTHER_STOP in found["other stop"]["notTriedNames"], found["other stop"]
    assert OTHER_ENTRY in results["other entry"].stdout, results["other entry"].stdout
    assert "the claim names another entry" not in results["other stop"].stdout
    for label, row in found.items():
        for condition in (ARGUMENTS, ADDRESS, DIRECT, TIME):
            named = sum(name.startswith(condition) for name in row["notTriedNames"])
            assert named + (condition in row["conditions"]) == 1, (label, condition, row)


SCALE = 17335192
OPENINGS = {"11": "61947328511", "12": "61947328512", "13": "61947328513"}


def private_bytes(n):
    return [(i * 37 + n * 101 + 11) % 256 for i in range(32)]


def markers():
    secrets = [private_bytes(1), private_bytes(2)]
    accounts = [list(hashlib.sha256(bytes(raw)).digest()) for raw in secrets]
    amounts = [str(amount * SCALE) for amount in (4, 5, 11, 15, 20, 21)]
    texts = [form for raw in secrets + accounts for form in forms({"values": raw})]
    return texts + amounts + list(OPENINGS.values())


def replaced(text, changes):
    for old, new in changes.items():
        assert old in text, old
        text = text.replace(old, new)
    return text


def marked_project(project):
    shutil.copytree(ROOT / "tests/PairVault", project)
    shutil.copy(ROOT / "examples/SharedPrice/Brief.json", project / "Brief.json")
    tests = project / "Tests.lean"
    changes = {
        "List.replicate 32 n": "(List.range 32).map fun i => (i * 37 + n * 101 + 11) % 256",
        "amount := amount)": f"amount := amount * {SCALE})",
        "amount := 20)": f"amount := {20 * SCALE})",
        "supply := 100": f"supply := {100 * SCALE}"}
    changes |= {f"some {name}": f"some ({name} * {SCALE})" for name in ("credit", "held", "kept")}
    text = replaced(tests.read_text(), changes)
    text = re.sub(r"(deposit \d+|withdraw \d \d+|leg) (11|12|13)\b",
                  lambda m: f"{m[1]} {OPENINGS[m[2]]}", text)
    tests.write_text(text)
    return text, (project / "Contract.lean").read_text()


PASS = "PASS unit deposit and withdraw"
FAIL = "FAIL unit deposit and withdraw: "
CLAIM_LINE = '''    claimContractCall(token, disclose(callCommitment(Token, "transferFrom"'''
VARIANTS = {
    "claim only below a limit": (
        {CLAIM_LINE: CLAIM_LINE.replace("claim", f"when amount <= {90 * SCALE} claim", 1)}, {},
        "pair 2: credits without a call: parent.amount"),
    "no allowance check": (
        {'    assert amount <= allowed, "allowance"\n': ""}, {},
        "expected refusal: Token.transferFrom: allowance, actual: accepted"),
    "anyone moves the tokens of the vault": (
        {"    requireContractCaller(disclose(holder))\n": ""}, {},
        "expected refusal: Token.transfer: wrongCaller, actual: accepted"),
    "anyone withdraws": (
        {'assert persistentHash32(secret) == user, "wrong user"': 'assert amount > 0, "zero"'}, {},
        "expected refusal: Vault.withdraw: wrong user, actual: accepted"),
    "subtraction without a covering assert": (
        {"when disclose(amount <= held) insert balances[disclose(holder)]": "insert balances[disclose(holder)]",
         "    assert amount <= allowed": "    when listed assert amount <= allowed",
         "    assert amount <= held": "    when funded assert amount <= held"},
        {"(deposit 11 ": "(deposit 95 ", "(pull 11)": "(pull 95)"},
        "pair 5: Token.transferFrom: preparation failed: ...Write `assert amount <= held` above the subtraction"),
    "withdraw without a debit": (
        {"insert credits[user] := old - amount": "insert credits[user] := old"}, {},
        "wrong credit"),
    "wrong expectation before a failing step": (
        {}, {"claim: arguments": "claim: opening", "p 5 95": "p 6 95"},
        "pair 4: pair refusal mismatch: expected unmatched claim: opening, "
        "actual unmatched claim: arguments"),
    "failing step after good pairs": ({}, {"p 5 95": "p 6 95"}, "wrong credit")}


def record_evidence(directory, project, runner):
    """Run the suite as noctium test does, with an evidence file."""
    work = Path(directory) / "evidence"
    artifacts, evidence = work / "artifacts", work / "evidence.json"
    work.mkdir()
    run(CLI, "compile", project / "Contract.lean", "--output", artifacts)
    search = run("lake", "env", "printenv", "LEAN_PATH").stdout.strip()
    env = dict(os.environ, LEAN_PATH=str(work) + os.pathsep + search)
    run("lean", f"--root={project}", "-o", work / "Contract.olean", project / "Contract.lean", env=env)
    names = " ".join(json.dumps(str(path)) for path in (artifacts, runner))
    source = (project / "Tests.lean").read_text() + (
        f"\n#eval Noctium.Testing.run tests {names} (some {json.dumps(str(evidence))})\n")
    suite = work / "Suite.lean"
    suite.write_text(source)
    run("lean", suite, env=env)
    return json.loads(evidence.read_text())


def public(directory, runner):
    """Run the shipped commands on marked private values and search everything that they write."""
    project = Path(directory) / "marked project"
    tests, contract = marked_project(project)
    seen = []

    def test(reject=None, found=(), absent=(), command=("test", project)):
        result = run(CLI, *command, reject=reject)
        output = result.stdout + result.stderr
        seen.append(output)
        for text in found:
            assert text in output, (text, output)
        for text in absent:
            assert text not in output, (text, output)

    report = Path(directory) / "report.json"
    alone = "PASS unit token alone"
    order = ", ".join(["accepted", "accepted", CLAIM, CLAIM, CIRCUIT, "refused before the circuit",
                       CIRCUIT, CIRCUIT, "accepted"])
    test(found=(PASS, alone, "2 passed, 0 failed", "PASS compiled circuit replay (2 calls)",
                "Vault.deposit: called only in pairs, counted apart", f"9 steps in order: {order}",
                "valid with another value: parent.amount and child.amount",
                "child without the parent: 1 tried, 0 valid"))
    test(command=("report", project, "--output", report),
         found=("Vault.deposit + Token.transferFrom: 1 accepted, 1 refused by a circuit",
                "Vault.deposit compiled replay: 0 accepted, 0 refused by the circuit, 0 refused before the "
                "circuit alone, see its pairs"))
    test(command=("report", project, "--check", report), found=("matches local evidence",))
    saved = json.loads(report.read_text())
    seen.append(report.read_text())
    assert saved["suite"]["calls"] == 2 and len(saved["suite"]["pairs"]) == 1
    assert saved["operations"]["Vault.deposit"]["pairs"] == {
        "accepted": 1, "refusedByCircuit": 1, "refusedBeforeCircuit": 0, "refusedByLedger": 2}
    assert "Operations without an accepted test call" not in saved, saved
    missed = "\n".join(saved["Rules without a test"])
    for entry, rule, tested in (("Vault.withdraw", "wrong user", True), ("Token.transferFrom", "allowance", True),
                                ("Vault.deposit", "wrong user", False), ("Token.transfer", "balance", False)):
        named = re.search(rf'^{re.escape(entry)} .*"{rule}"', missed, re.MULTILINE)
        assert (named is None) == tested, (entry, rule, missed)

    evidence = record_evidence(directory, project, runner)
    seen.append(json.dumps(evidence))
    assert evidence["calls"] == 2 and evidence["replay"] == "pass"
    assert [row["test"] for row in evidence["pairs"]] == ["deposit and withdraw"]

    (project / "Contract.lean").write_text(replaced(contract, {"entry deposit": "entry approve"}))
    (project / "Tests.lean").write_text(replaced(tests, {"Vault.deposit": "Vault.approve"}))
    test(found=("2 passed, 0 failed", "Vault.approve + Token.transferFrom: 1 accepted"))
    for label, (source, suite, reason) in VARIANTS.items():
        (project / "Contract.lean").write_text(replaced(contract, source))
        (project / "Tests.lean").write_text(replaced(tests, suite))
        start, _, rest = reason.partition("...")
        test(reject=FAIL + start, absent=(PASS,), found=(rest, f"{alone}\n1 passed, 1 failed"))
        print("public refusal:", label, flush=True)
    for text in seen:
        for marker in markers():
            assert marker not in text, "a private input reached the public output"
    (project / "Contract.lean").write_text(contract)
    (project / "Tests.lean").write_text(
        "import Contract\nimport Noctium.Testing.Pair\nopen Noctium.Testing\ntest_interface Vault\n"
        "def tests := [unit \"alone\" do\n  let v ← Vault.deploy (List.replicate 32 4)\n"
        "  discard (call v (Vault.deposit (List.replicate 32 1) 5 "
        f"{hash_text(1)} 2))]\n")
    test(reject="source tests do not provide readSelf", absent=("PASS unit",))
    print("PASS private values, public counts and refusals")


def hash_text(n):
    return list(hashlib.sha256(bytes([n] * 32)).digest())


def main():
    target = runpy.run_path(str(ROOT / "scripts/cargo_target.py"))["use_checkout_target"](ROOT)
    runner = target / "debug/noctium-replay"
    run("lake", "build", "Noctium.Testing.Pair")
    scratch = ROOT / "build/experiments"
    scratch.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=scratch) as directory:
        bundles, traces = fixtures(directory, runner)
        bundle = lambda label: bundles[
            {"Coins": "PairFaults", "Shares": "PairFeatures", "Lots": "PairStops"}.get(
                traces[label][0]["deployed"], "PairContracts")]
        run(runner, "check-replay", bundle("missing"), reject="operation claimcontractcall")
        typed = Path(directory) / "typed"
        run(CLI, "compile", "tests/ContractCaller.lean", "--output", typed)
        run(runner, "check-tests", typed,
            reject="a typed call does not run yet, a pair test needs claimContractCall")
        started = time.monotonic()

        def replay(label):
            reason = FAULTS.get(label)
            trace = traces[label]
            result = run(runner, "replay-pairs", bundle(label), trace=trace, private=steps(trace),
                         reject=reason)
            if reason is None:
                order = f"  {len(steps(trace))} steps in order: {ORDERS[label]}\n"
                assert order in result.stdout, result.stdout
            return result

        pool = ThreadPoolExecutor(WORKERS)
        waiting = {label: pool.submit(replay, label) for label in traces}
        failed = {label: error for label, job in waiting.items() if (error := job.exception())}
        assert not failed, "\n".join(f"{label}: {error}" for label, error in failed.items())
        results = {label: job.result() for label, job in waiting.items()}
        print(f"{len(ORDERS)} traces agree, {len(FAULTS)} faulty traces refused, "
              f"{time.monotonic() - started:.0f} s", flush=True)
        for label in ("missing", "shopping"):
            print(results[label].stdout)
            for name, row in summary(results[label]).items():
                assert row["refusedByLedger"] and row["otherValidPairs"], (name, row)
                assert row["conditions"]["child without the parent"]["tried"], (name, row)
        check_counts(results)
        legs = json.loads(results["missing"].stderr)["legs"]
        assert WITHDRAWAL == {key: legs["Vault.withdraw"][key] for key in WITHDRAWAL}, legs["Vault.withdraw"]
        others = summary(results["missing"])["Vault.deposit + Token.transfer"]["otherValidPairs"]
        assert "parent.amount and child.amount" in others, others
        assert "parent.opening and child opening" in others, others
        faults = false_sources(pool, runner, bundle("missing"), traces["missing"])
        faults += false_sources(pool, runner, bundle("shopping"), traces["shopping"])
        print(f"{faults} false source runs refused", flush=True)
        free = {}
        for label, index in FREE:
            survivors, count = sweep(pool, runner, bundle(label), traces[label], index)
            print(f"{label} {index}: {count} edits, not checked: {sorted(survivors)}, "
                  f"{time.monotonic() - started:.0f} s", flush=True)
            free[label, index] = survivors
        public(directory, runner)
        assert free == FREE, free
        print("pair trace checks passed")


if __name__ == "__main__":
    main()
