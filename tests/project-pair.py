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
    "two deployments": "accepted, accepted", "two claims": CLAIM,
    "single call": "accepted, accepted"} | dict.fromkeys(
        ("exact amount", "no amount", "no clock", "clock", "wide amount", "chosen coins"), "accepted")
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
COUNT_NAMES = ("refusedByCircuit", "refusedByLedger", "agreeWithSource", "withoutCall", "notTried")
ARGUMENTS, DIRECT = "child arguments from the changed claim", "child without the parent"
ADDRESS, TIME = "child address from the changed claim", "block time"
COUNTS = {
    "exact amount": ((297, 42, 19, 0, 0), {ARGUMENTS: (11, 11), DIRECT: (1, 1)}),
    "wide amount": ((303, 47, 24, 0, 0), {ARGUMENTS: (16, 16), DIRECT: (1, 1)}),
    "chosen coins": ((588, 51, 39, 0, 0), {ADDRESS: (2, 2), ARGUMENTS: (22, 22), DIRECT: (1, 1)}),
    "no amount": ((588, 50, 38, 1, 0), {ADDRESS: (2, 2), ARGUMENTS: (21, 21), DIRECT: (1, 1)}),
    "no clock": ((586, 51, 38, 0, 1), {ADDRESS: (2, 2), ARGUMENTS: (22, 22), DIRECT: (1, 1)}),
    "clock": ((612, 51, 42, 0, 0), {TIME: (4, 3), ADDRESS: (2, 2), ARGUMENTS: (22, 22), DIRECT: (1, 1)})}
UNSAMPLED = "accepted calls without changed values"
WITHDRAWAL = {"pairs": 1, "refusedByCircuit": 4757, "refusedByLedger": 62, "agreeWithSource": 34,
              "notTried": 3}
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
            inputs = row[side].get("visit", {}).get("inputs", {})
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


def fixtures(directory):
    bundles = {}
    for name in ("PairContracts", "PairFaults", "PairFeatures"):
        bundles[name] = Path(directory) / name
        run(CLI, "compile", f"tests/{name}.lean", "--output", bundles[name])
        module = Path(directory) / f"tests/{name}.olean"
        module.parent.mkdir(exist_ok=True)
        run("lake", "env", "lean", "-o", module, f"tests/{name}.lean")
    search = run("lake", "env", "printenv", "LEAN_PATH").stdout.strip()
    env = dict(os.environ, LEAN_PATH=str(directory) + os.pathsep + search)
    rows = run("lean", "--run", "tests/PairReplay.lean", env=env).stdout.splitlines()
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


def corrupted(rows, index, path, edit):
    rows = copy.deepcopy(rows[:index + 1])
    parent = rows[index]
    for key in path[:-1]:
        parent = parent[key]
    if edit is None:
        parent[path[-1]] = changed_again(parent[path[-1]])
    else:
        edit(parent)
    return rows


def sweep(pool, runner, bundle, trace, index):
    """Try each edit of one record after an unchanged beginning. Return the places that nobody checks."""
    rows = [{key: value for key, value in row.items() if key != "changes"} for row in trace]
    run(runner, "replay-pairs", bundle, trace=rows[:index + 1], reject=UNSAMPLED)
    tries = list(edits(rows[index]))

    def survives(entry):
        path, edit = entry
        result = run(runner, "replay-pairs", bundle, trace=corrupted(rows, index, path, edit),
                     reject="")
        return UNSAMPLED in result.stdout

    survivors = {"/".join(str(part) for part in path if not isinstance(part, int) and part not in "+-")
                 for (path, _), kept in zip(tries, pool.map(survives, tries), strict=True) if kept}
    return survivors, len(tries)


def agreeing(trace, side, names):
    """The changed pair in which only these inputs of one side differ from the honest pair."""
    row = trace[0]
    honest = row[side]["visit"]["inputs"]
    for index, change in enumerate(row["changes"]):
        if "left" not in change or change["address"] != row["right"]["address"]:
            continue
        inputs = change[side]["visit"]["inputs"]
        if {name for name in honest if inputs[name] != honest[name]} == names and all(
                change[other]["before"] == row[other]["before"] and change[other]["refused"] is False
                for other in ("left", "right")):
            return index
    raise AssertionError(("no such change", side, names))


def false_sources(pool, runner, bundle, trace, side, names):
    """A valid changed pair must fail when its new source run gives anything else."""
    trace = trace[:1]
    place = agreeing(trace, side, names)
    rerun = trace[0]["changes"][place][side]
    faults = [("refused",), *((("visit", key) + (field,)) for key in ("after", "outputs", "walletAfter")
                              for field in rerun["visit"][key])]
    if rerun["visit"]["claims"]:
        faults += [("visit", "claims", 0, "fields", 0), ("visit", "claims", 0, "address", 0)]

    def refuses(path):
        rows = copy.deepcopy(trace)
        node = rows[0]["changes"][place][side]
        for key in path[:-1]:
            node = node[key]
        value = node[path[-1]]
        node[path[-1]] = value[:-1] if isinstance(value, list) else changed_again(value)
        run(runner, "replay-pairs", bundle, trace=rows, reject="pair 1: changed ", private=rows)

    list(pool.map(refuses, faults))
    refusal = next(index for index, change in enumerate(trace[0]["changes"])
                   if "left" in change and change[side]["refused"])
    refused_run = trace[0]["changes"][refusal][side]
    field = next(iter(refused_run["visit"]["after"]))
    for path, value in (("refused",), False), (("visit", "after"), {field: "1"}), (
            ("visit", "outputs"), {field: "1"}):
        rows = copy.deepcopy(trace)
        node = rows[0]["changes"][refusal][side]
        for key in path[:-1]:
            node = node[key]
        node[path[-1]] = value
        run(runner, "replay-pairs", bundle, trace=rows, reject="pair 1: changed ", private=rows)
    return len(faults) + 3


def summary(result):
    operations = json.loads(result.stderr)["operations"]
    return {name: row["changed"] for name, row in operations.items() if row["accepted"]}


def check_counts(results):
    """The counts that a change of the counting code would move, one trace for each."""
    found = {label: next(iter(summary(results[label]).values())) for label in COUNTS}
    for label, expected in COUNTS.items():
        row = found[label]
        conditions = {name: (item["tried"], item["valid"]) for name, item in row["conditions"].items()}
        counts = tuple(row[name] for name in COUNT_NAMES)
        assert (counts, conditions) == expected, (label, counts, conditions)
    names = found["chosen coins"]["otherValidPairs"]
    assert "parent.target and child address" in names, names
    assert found["wide amount"]["sameClaimOtherBook"] == ["parent.amount"]
    assert found["exact amount"]["sameClaimOtherBook"] == []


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
        {'assert eq(persistentHash32(secret), user), "wrong user"': 'assert amount > 0, "zero"'}, {},
        "expected refusal: Vault.withdraw: wrong user, actual: accepted"),
    "withdraw without a debit": (
        {"insert credits[user] := sub(old, amount)": "insert credits[user] := old"}, {},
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
                "Vault.deposit compiled replay: NOT TESTED alone, see its pairs"))
    test(command=("report", project, "--check", report), found=("matches local evidence",))
    saved = json.loads(report.read_text())
    seen.append(report.read_text())
    assert saved["suite"]["calls"] == 2 and len(saved["suite"]["pairs"]) == 1
    assert saved["operations"]["Vault.deposit"]["pairs"] == {
        "accepted": 1, "refusedByCircuit": 1, "refusedBeforeCircuit": 0, "refusedByLedger": 2}

    evidence = record_evidence(directory, project, runner)
    seen.append(json.dumps(evidence))
    assert evidence["calls"] == 2 and evidence["replay"] == "pass"
    assert [row["test"] for row in evidence["pairs"]] == ["deposit and withdraw"]

    for label, (source, suite, reason) in VARIANTS.items():
        (project / "Contract.lean").write_text(replaced(contract, source))
        (project / "Tests.lean").write_text(replaced(tests, suite))
        test(reject=FAIL + reason, absent=(PASS,), found=(f"{alone}\n1 passed, 1 failed",))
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
        bundles, traces = fixtures(directory)
        bundle = lambda label: bundles[
            "PairFeatures" if label == "shopping" else
            "PairFaults" if traces[label][0]["left"]["contract"] == "Till" else "PairContracts"]
        run(runner, "check-replay", bundle("missing"), reject="operation claimcontractcall")
        typed = Path(directory) / "typed"
        run(CLI, "compile", "tests/ContractCaller.lean", "--output", typed)
        run(runner, "check-tests", typed,
            reject="a typed call does not run yet, a pair test needs claimContractCall")
        started = time.monotonic()

        def replay(label):
            reason = FAULTS.get(label)
            trace = traces[label]
            result = run(runner, "replay-pairs", bundle(label), trace=trace, private=trace,
                         reject=reason)
            if reason is None:
                order = f"  {len(trace)} steps in order: {ORDERS[label]}\n"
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
                assert row["refusedByCircuit"] and row["refusedByLedger"], (name, row)
                assert row["agreeWithSource"] and row["otherValidPairs"], (name, row)
                assert row["conditions"]["child without the parent"]["tried"], (name, row)
        check_counts(results)
        withdrawal = summary(results["missing"])["Vault.withdraw + Token.transfer"]
        assert withdrawal.items() >= WITHDRAWAL.items(), withdrawal
        assert "child.amount (no statement that the ledger can read)" in withdrawal["notTriedNames"]
        others = summary(results["missing"])["Vault.deposit + Token.transfer"]["otherValidPairs"]
        assert "parent.amount and child.amount" in others, others
        assert "parent.opening and child opening" in others, others
        faults = false_sources(pool, runner, bundle("missing"), traces["missing"], "left", {"opening"})
        faults += false_sources(pool, runner, bundle("shopping"), traces["shopping"], "right", {"amount"})
        print(f"{faults} false source runs refused", flush=True)
        for label, index in (("missing", 0), ("single call", 0), ("duplicate", 1), ("balance", 1), ("parent", 1), ("shopping", 0),
                             ("shopping", 2), ("shopping", 3)):
            survivors, count = sweep(pool, runner, bundle(label), traces[label], index)
            print(f"{label} {index}: {count} edits, not checked: {sorted(survivors)}, "
                  f"{time.monotonic() - started:.0f} s", flush=True)
            allowed = {"left/address", "seconds"} | {
                "single call": {"right/address"}, "duplicate": {"opening"},
                "parent": {"left/visit/inputs/amount", "left/visit/inputs/opening"}}.get(label, set())
            assert survivors <= allowed, survivors - allowed
        public(directory, runner)
        print("pair trace checks passed")


if __name__ == "__main__":
    main()
