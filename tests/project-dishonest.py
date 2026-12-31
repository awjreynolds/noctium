from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
import json
from pathlib import Path
from shlex import quote
import shutil
import runpy
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
import random_contracts

CLI = ROOT / ".lake/build/bin/noctium"
TARGET = runpy.run_path(str(ROOT / "scripts/cargo_target.py"))["use_checkout_target"](ROOT)
HOST = TARGET / "debug/noctium-replay"
CONSTRAINTS = {"assert", "constrain_bits", "constrain_eq", "constrain_to_boolean"}
SUITES = ["examples/SharedPrice", "examples/Token", "tests/DishonestProver",
          "tests/ReplayArguments", "tests/ReplayCollections", "tests/ReplayPrivate"]
IMPLIED = ROOT / "tests/project-dishonest.json"


def run(*args, **options):
    return subprocess.run(args, cwd=ROOT, text=True, capture_output=True, **options)


def capture(suite, work):
    bundle = work / "bundle"
    source = ROOT / suite / "Contract.lean"
    result = run(CLI, "compile", source, "--output", bundle)
    assert result.returncode == 0, result.stderr
    built = run("lake", "env", "lean", f"--root={source.parent}",
                "-o", work / "Contract.olean", source)
    assert built.returncode == 0, built.stdout
    recorder = work / "recorder"
    calls = work / "calls.json"
    recorder.write_text(f'''#!/bin/sh
if [ "$1" = replay ]; then
  tee {quote(str(calls))} | {quote(str(HOST))} "$@"
else
  exec {quote(str(HOST))} "$@"
fi
''')
    recorder.chmod(0o755)
    path = run("lake", "env", "printenv", "LEAN_PATH").stdout.strip()
    tests = (ROOT / suite / "Tests.lean").read_text()
    paths = " ".join(json.dumps(str(path)) for path in (bundle, recorder))
    runner = f"#eval Noctium.Testing.run tests {paths}"
    result = run("lake", "env", "env", f"LEAN_PATH={work}:{path}", "lean", "--stdin",
                 input=f"{tests}\n{runner}\n")
    assert result.returncode == 0, result.stdout + result.stderr
    accepted = [call for call in json.loads(calls.read_text()) if "operation" in call and not call["refused"]]
    for call in accepted:
        for field in ("wallet", "walletAfter", "walletCalls", "uncheckedWallet"):
            call.pop(field, None)
    metadata = json.loads((bundle / "noctium.json").read_text())
    metadata.pop("hostWitnessPlans", None)
    (bundle / "noctium.json").write_text(json.dumps(metadata))
    return bundle, json.dumps(accepted)


def replay(bundle, calls):
    result = run(HOST, "replay", bundle, input=calls)
    return result.returncode, result.stdout


def record(bundle, metadata, entry, circuit):
    text = json.dumps(circuit)
    (bundle / entry["nativeCircuitFile"]).write_text(text)
    entry["nativeCircuitSha256"] = sha256(text.encode()).hexdigest()
    (bundle / "noctium.json").write_text(json.dumps(metadata))


def describe(circuit, index):
    made = {step.get("output"): step for step in circuit["instructions"]}

    def term(wire, depth=0):
        step = made.get(wire)
        if step is None or step["op"] in ("public_input", "private_input") or depth == 3:
            return wire.removeprefix("%input_")
        parts = [term(step[key], depth + 1) for key in ("bit", "a", "b", "val") if key in step]
        return f"{step['op']}({', '.join(parts)})"

    step = circuit["instructions"][index]
    parts = [term(step[key]) for key in ("cond", "a", "b", "val") if key in step]
    return " ".join([step["op"], *parts, *([str(step["bits"])] if "bits" in step else [])])


def remove(bundle, calls, work, index):
    copy = work / f"copy-{index}"
    shutil.copytree(bundle, copy)
    metadata = json.loads((copy / "noctium.json").read_text())
    [contract] = metadata["contracts"]
    [entry] = contract["entrypoints"]
    circuit = json.loads((copy / entry["nativeCircuitFile"]).read_text())
    if index is None:
        name = "communications commitment"
        circuit["do_communications_commitment"] = False
    else:
        name = describe(circuit, index)
        del circuit["instructions"][index]
    record(copy, metadata, entry, circuit)
    code, report = replay(copy, calls)
    shutil.rmtree(copy)
    faults = [line.strip() for line in report.splitlines() if line.startswith("    FAIL ")]
    assert (code == 0) != bool(faults), (name, report)
    return name, faults


def sweep(suite, directory):
    work = Path(directory) / Path(suite).name
    work.mkdir()
    bundle, calls = capture(suite, work)
    code, report = replay(bundle, calls)
    assert code == 0 and "This is a sample. It does not prove" in report, report
    assert "NOT CHECKED" not in report and "NOT JUDGED" not in report, report
    [path] = bundle.glob("*.impact.json")
    circuit = json.loads((bundle / json.loads(path.read_text())["nativeCircuitFile"]).read_text())
    steps = circuit["instructions"]
    indexes = [i for i, step in enumerate(steps) if step["op"] in CONSTRAINTS]
    indexes.append(None)
    with ThreadPoolExecutor(6) as pool:
        return list(pool.map(lambda index: remove(bundle, calls, work, index), indexes))


def summary(bundle, calls):
    result = run(HOST, "replay", bundle, "--summary", input=json.dumps(calls))
    assert result.returncode == 0, result.stdout
    [row] = json.loads(result.stderr)["changedValues"].values()
    counts = random_contracts.read_summary(result.stderr)["changes"]
    assert counts["tried"] == row["tried"] and counts["refused by the circuit"] == row["refused"]
    return row


def owned(directory):
    work = Path(directory) / "Owned"
    work.mkdir()
    bundle, calls = capture("examples/Owned", work)
    calls = json.loads(calls)
    call = next(row for row in calls if row["operation"] == "transfer" and len(row["before"]["balances"]) == 2)
    mint = next(row for row in calls if row["operation"] == "mint" and len(row["before"]["balances"]) == 1)
    once, twice = summary(bundle, [call]), summary(bundle, [call, call])
    assert (twice["tried"], twice["refused"], twice["notRefused"]) == (once["tried"], once["refused"], once["notRefused"])
    assert twice["trials"] == 2 * once["trials"] > 2 * once["tried"], (once, twice)
    print("PASS repeated trials count once as a change")
    kept = summary(bundle, [mint])["notRefused"]["another call that the source accepts"]
    assert kept["amount"]["withOthers"] and kept["to"]["alone"] and "secret" not in kept, kept
    print("PASS an unchanged input is not named")
    metadata = json.loads((bundle / "noctium.json").read_text())
    [entry] = [entry for entry in metadata["contracts"][0]["entrypoints"] if entry["name"] == "transfer"]
    circuit = json.loads((bundle / entry["nativeCircuitFile"]).read_text())
    renamed = json.dumps(circuit).replace('"%input_amount"', '"%input_unmapped"')
    assert json.loads(renamed) != circuit
    record(bundle, metadata, entry, json.loads(renamed))
    code, report = replay(bundle, json.dumps([call]))
    assert code == 1 and "FAIL changed amount: no wire of the circuit carries it" in report, report
    assert "accepted, but the source refuses it" not in report, report
    print("PASS an unmapped input is a fault and gets no verdict")
    [shown] = [step["output"] for step in circuit["instructions"]
               if step["op"] == "cond_select" and step["bit"] == "%input_listed" and step["a"] == "0x01"]
    [popped] = [step for step in circuit["instructions"] if step["op"] == "impact" and shown in step["inputs"]]
    popped["inputs"] = ["0x01" if value == shown else value for value in popped["inputs"]]
    record(bundle, metadata, entry, circuit)
    code, report = replay(bundle, json.dumps([call]))
    fault = "FAIL changed listed and into: accepted with a value that the ledger does not hold"
    assert code == 1 and fault in report, report
    print("PASS an unpublished membership flag is caught together with its value")


def planted(bundle, calls, change):
    metadata = json.loads((bundle / "noctium.json").read_text())
    [entry] = metadata["contracts"][0]["entrypoints"]
    path = bundle / entry["nativeCircuitFile"]
    original = path.read_text()
    circuit = json.loads(original)
    record(bundle, metadata, entry, change(circuit) or circuit)
    code, report = replay(bundle, calls)
    record(bundle, metadata, entry, json.loads(original))
    return code, [line.strip() for line in report.splitlines() if line.startswith("    FAIL ")], report


def untie(chunk):
    def change(circuit):
        wire = f"%input_sender_call_chunk_{chunk}"
        rows = [step for step in circuit["instructions"]
                if step["op"] == "test_eq" and wire in (step["a"], step["b"])]
        assert len(rows) == 1, rows
        rows[0]["a"] = rows[0]["b"] = wire
    return change


def arguments(directory):
    work = Path(directory) / "Arguments"
    work.mkdir()
    bundle, calls = capture("tests/ReplayArguments", work)
    code, faults, report = planted(bundle, calls, lambda circuit: None)
    assert code == 0 and not faults and "NOT CHANGED" not in report, report
    [call] = json.loads(calls)
    kept = summary(bundle, [call])["notRefused"]["another call that the source accepts"]
    single = {"empty", "only"}
    shared = {name for name in call["inputs"] if name not in {"secret", "sender"} | single}
    assert {name for name in shared if kept.get(name, {}).get("alone")} == shared, kept
    assert "sender" not in kept and "secret" not in kept, kept
    assert set(summary(bundle, [call])["notRefused"]["only one possible value, nothing to change"]) == single
    print("PASS each shared private argument reaches the wires of the circuit")
    fault = "FAIL changed sender: accepted, but the source refuses it"
    for chunk in (0, 1):
        code, faults, report = planted(bundle, calls, untie(chunk))
        assert code == 1 and fault in faults, report
    print("PASS a sender chunk without its tie to the hash is caught")
    rename = lambda circuit: json.loads(json.dumps(circuit).replace("%input_secret_byte_", "%input_lost_byte_"))
    code, faults, report = planted(bundle, calls, rename)
    wires = {f"FAIL changed lost_byte_{index}: no value of the source owns this wire" for index in range(32)}
    assert code == 1 and report.endswith("\n33 replay faults\n"), report
    assert set(faults) == wires | {"FAIL changed secret: no wire of the circuit carries it"}, report
    print("PASS a private value without a wire is a fault and is never reported as accepted")
    for name in call["inputs"]:
        fewer = dict(call, changes=[change for change in call["changes"] if name not in change["names"]])
        _, faults, _ = planted(bundle, json.dumps([fewer]), lambda circuit: None)
        expected = [] if name in single else [f"FAIL changed {name}: no trial gave its wires another valid value"]
        assert faults == expected, (name, faults)
    middle = [change for change in call["changes"]
              if change["inputs"]["memo"]["values"][31] == call["inputs"]["memo"]["values"][31]]
    assert len(middle) < len(call["changes"])
    _, faults, _ = planted(bundle, json.dumps([dict(call, changes=middle)]), lambda circuit: None)
    assert faults == ["FAIL changed memo: no trial gave its wires another valid value"], faults
    print("PASS a private value that no trial changes is a fault")


POINTS = [("0", "1"), ("28336281903124990867587793011069573392383982287722241916350956173377953689573", "39385640392217313770878525135509063452020585410343666726093009378539878503883")]
KINDS = {
    "point": [{"kind": "jubjubPoint", "x": x, "y": y} for x, y in POINTS],
    "scalar": [{"kind": "jubjubScalar", "value": value} for value in ("1", "2")],
    "base": [{"kind": "foreign", "type": "Secp256k1Base", "bytes": [value] + [0] * 31} for value in (9, 10)],
    "text": [{"kind": "opaqueString", "value": value} for value in ("one", "two")],
    "blob": [{"kind": "opaqueBytes", "values": value} for value in ([1, 2], [1, 3])],
}


def kinds(directory):
    bundle = Path(directory) / "Kinds"
    result = run(CLI, "compile", ROOT / "tests/ReplayKinds/Contract.lean", "--output", bundle)
    assert result.returncode == 0, result.stderr
    empty = {"kind": "bytes", "values": []}
    given = {name: values[0] for name, values in KINDS.items()} | {"empty": empty, "only": "0"}
    result = dict(before={"stored": False}, after={"stored": True}, outputs={}, refused=False)

    def change(name, value):
        return dict(result, names=[name], state=None, inputs=given | {name: value})

    changes = [change(name, values[1]) for name, values in KINDS.items()]
    call = dict(result, operation="store", inputs=given)
    kept = summary(bundle, [dict(call, changes=changes)])["notRefused"]
    assert kept["another call that the source accepts"].keys() == KINDS.keys(), kept
    assert kept["tried only with valid values of its type"].keys() == KINDS.keys(), kept
    assert kept["only one possible value, nothing to change"].keys() == {"empty", "only"}, kept
    print("PASS every other kind of argument changes its wires, and the report names the limits")
    for name in KINDS:
        fewer = [row for row in changes if row["names"] != [name]]
        code, report = replay(bundle, json.dumps([dict(call, changes=fewer)]))
        assert code == 1 and f"FAIL changed {name}: no trial gave its wires another valid value" in report, report
    invalid = [("point", dict(KINDS["point"][0], y="2")), ("scalar", dict(KINDS["scalar"][0], value="01")),
               ("base", dict(KINDS["base"][0], bytes=[255] * 32)), ("text", {"kind": "text", "value": "two"}),
               ("blob", {"kind": "opaqueBytes", "values": [256]}), ("empty", {"kind": "bytes", "values": [0]}),
               ("only", "1")]
    for name, value in invalid:
        code, report = replay(bundle, json.dumps([dict(call, changes=[*changes, change(name, value)])]))
        assert code == 1 and f"changed values: invalid input '{name}'" in report, (name, report)
    print("PASS an unchanged or invalid value of every other kind ends red")


def main():
    implied = json.loads(IMPLIED.read_text())
    scratch = ROOT / "build/experiments"
    scratch.mkdir(exist_ok=True, parents=True)
    wrong = []
    selected = set(sys.argv[1:]) or None
    with TemporaryDirectory(dir=scratch) as directory:
        if selected is None or "examples/Owned" in selected:
            owned(directory)
        if selected is None or "tests/ReplayArguments" in selected:
            arguments(directory)
        if selected is None:
            kinds(directory)
        for suite in SUITES if selected is None else selected - {"examples/Owned"}:
            rows = sweep(suite, directory)
            caught = [name for name, faults in rows if faults]
            print(f"{suite}: {len(caught)} of {len(rows)} removed constraints caught")
            for name, faults in rows:
                reason = faults[0] if faults else implied.get(suite, {}).get(name, "NOT CAUGHT")
                print(f"  {name}: {reason}")
            missed = {name for name, faults in rows if not faults}
            wrong += [(suite, name) for name in missed ^ implied.get(suite, {}).keys()]
    assert not wrong, wrong


if __name__ == "__main__":
    main()
