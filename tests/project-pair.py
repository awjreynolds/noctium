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
    "two deployments": "accepted, accepted"}
FAULTS = {
    "credit without a claim": "pair 2: Vault.silent made no contract call claim",
    "credit alone": "pair 2: Vault.silent made no contract call claim",
    "other child refused": "pair 2: the refused Token.transfer is not the call that "
                           "Vault.deposit claims: opening, arguments",
    "wrong opening hides a gift": "pair 2: pair refusal mismatch: expected unmatched claim: "
                                  "arguments, actual unmatched claim: opening"}
UNSAMPLED = "accepted pairs without changed values"
FREE = {
    "seconds": "inside the allowed time, or absent where nobody reads it",
    "left/address": "before the first pair fixes it",
    "opening": "beside two equal claims",
    "left/visit/inputs/amount": "of a refused withdrawal above the credit",
    "left/visit/inputs/opening": "of a refused withdrawal"}
WITHDRAWAL = {"pairs": 1, "refusedByCircuit": 4757, "refusedByLedger": 62, "agreeWithSource": 13,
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
    for name in ("PairContracts", "PairFeatures"):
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
    return len(faults)


def summary(result):
    operations = json.loads(result.stderr)["operations"]
    return {name: row["changed"] for name, row in operations.items() if row["accepted"]}


SCALE = 17335192
OPENINGS = {"11": "61947328511", "12": "61947328512"}


def private_bytes(n):
    return [(i * 37 + n * 101 + 11) % 256 for i in range(32)]


def markers():
    secrets = [private_bytes(1), private_bytes(3)]
    accounts = [list(hashlib.sha256(bytes(raw)).digest()) for raw in secrets]
    amounts = [str(amount * SCALE) for amount in (4, 5, 20, 81)]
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
        "supply := 100": f"supply := {100 * SCALE}"}
    changes |= {f"some {name}": f"some ({name} * {SCALE})" for name in ("credit", "held", "kept")}
    text = replaced(tests.read_text(), changes)
    text = re.sub(r"(deposit \d+|leg) (11|12)\b", lambda m: f"{m[1]} {OPENINGS[m[2]]}", text)
    tests.write_text(text)
    return tests.read_text(), (project / "Contract.lean").read_text()


PASS = "PASS unit credit only with the transfer"
FAIL = "FAIL unit credit only with the transfer: "
BALANCE = '''    assert amount <= held, "balance"
'''
CLAIM_LINE = "    claimContractCall("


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
    test(found=(PASS, alone, "2 passed, 0 failed", "PASS compiled circuit replay (2 calls)",
                "Vault.deposit: called only in pairs, counted apart",
                f"5 pairs in order: accepted, {CLAIM}, {CLAIM}, {CIRCUIT}, accepted",
                "another valid pair: parent.amount and child.amount"))
    test(command=("report", project, "--output", report),
         found=("Vault.deposit + Token.transfer: 2 accepted, 1 refused by a circuit",
                "Vault.deposit compiled replay: NOT TESTED alone, see its pairs"))
    test(command=("report", project, "--check", report), found=("matches local evidence",))
    saved = json.loads(report.read_text())
    seen.append(report.read_text())
    assert saved["suite"]["calls"] == 2 and len(saved["suite"]["pairs"]) == 1
    assert saved["operations"]["Vault.deposit"]["pairs"] == {
        "accepted": 2, "refusedByCircuit": 1, "refusedBeforeCircuit": 0, "refusedByLedger": 2}

    evidence = record_evidence(directory, project, runner)
    seen.append(json.dumps(evidence))
    assert evidence["calls"] == 2 and evidence["replay"] == "pass"
    assert [row["test"] for row in evidence["pairs"]] == ["credit only with the transfer"]

    guarded = CLAIM_LINE.replace("claim", f"when amount <= {50 * SCALE} claim", 1)
    unguarded = replaced(contract, {BALANCE: ""})
    faulty = {
        "claim only below a limit": (
            replaced(contract, {CLAIM_LINE: guarded}), tests,
            "pair 4: Vault.deposit made no contract call claim"),
        "no balance check": (
            unguarded, tests, "expected refusal: Token.transfer: balance"),
        "wrong expectation before a failing step": (
            contract, replaced(tests, {"claim: arguments": "claim: opening", "e 25 75": "e 26 75"}),
            "pair 3: pair refusal mismatch: expected unmatched claim: opening, "
            "actual unmatched claim: arguments"),
        "failing step after good pairs": (
            contract, replaced(tests, {"e 25 75": "e 26 75"}), "wrong credit")}
    for label, (source, suite, reason) in faulty.items():
        (project / "Contract.lean").write_text(source)
        (project / "Tests.lean").write_text(suite)
        test(reject=FAIL + reason, absent=(PASS,), found=("0 passed, 2 failed" if source == unguarded else f"{alone}\n1 passed, 1 failed",))
        print("public refusal:", label, flush=True)
    for text in seen:
        for marker in markers():
            assert marker not in text, "a private input reached the public output"
    (project / "Contract.lean").write_text(contract)
    (project / "Tests.lean").write_text(
        "import Contract\nimport Noctium.Testing.Pair\nopen Noctium.Testing\ntest_interface Vault\n"
        "def tests := [unit \"alone\" do\n  let v ← Vault.deploy (List.replicate 32 4) (List.replicate 32 3)\n"
        "  discard (call v (Vault.deposit (List.replicate 32 1) 5 "
        f"{hash_text(1)} 2))]\n")
    test(reject="claimContractCall", absent=("PASS unit",))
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
        bundle = lambda label: bundles["PairFeatures" if label == "shopping" else "PairContracts"]
        run(runner, "check-replay", bundle("missing"), reject="operation claimcontractcall")
        started = time.monotonic()

        def replay(label):
            reason = FAULTS.get(label)
            trace = traces[label]
            result = run(runner, "replay-pairs", bundle(label), trace=trace, private=trace,
                         reject=reason)
            if reason is None:
                order = f"  {len(trace)} pairs in order: {ORDERS[label]}\n"
                assert order in result.stdout, result.stdout
            return result

        pool = ThreadPoolExecutor(WORKERS)
        results = dict(zip(traces, pool.map(replay, traces), strict=True))
        print(f"{len(ORDERS)} traces agree, {len(FAULTS)} faulty traces refused, "
              f"{time.monotonic() - started:.0f} s", flush=True)
        for label in ("missing", "shopping"):
            print(results[label].stdout)
            for name, row in summary(results[label]).items():
                assert row["refusedByCircuit"] and row["refusedByLedger"], (name, row)
                assert row["agreeWithSource"] and row["otherValidPairs"], (name, row)
                assert (row["notTried"] == 0) <= (not row["notTriedNames"]), (name, row)
        withdrawal = summary(results["missing"])["Vault.withdraw + Token.transfer"]
        assert withdrawal.items() >= WITHDRAWAL.items(), withdrawal
        assert "child.amount (no statement that the ledger can read)" in withdrawal["notTriedNames"]
        others = summary(results["missing"])["Vault.deposit + Token.transfer"]["otherValidPairs"]
        assert "parent.amount and child.amount" in others, others
        assert "parent.opening and child opening" in others, others
        faults = false_sources(pool, runner, bundle("missing"), traces["missing"], "left", {"opening"})
        faults += false_sources(pool, runner, bundle("shopping"), traces["shopping"], "right", {"amount"})
        print(f"{faults} false source runs refused", flush=True)
        for label, index in (("missing", 0), ("duplicate", 1), ("balance", 1), ("parent", 1), ("shopping", 0),
                             ("shopping", 2), ("shopping", 3)):
            survivors, count = sweep(pool, runner, bundle(label), traces[label], index)
            print(f"{label} {index}: {count} edits, not checked: {sorted(survivors)}, "
                  f"{time.monotonic() - started:.0f} s", flush=True)
            allowed = {place for place in FREE if label == "parent" or not place.startswith("left/visit")}
            assert survivors <= allowed, survivors - allowed
        public(directory, runner)
        print("pair trace checks passed")


if __name__ == "__main__":
    main()
