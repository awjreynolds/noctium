from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
import json
from pathlib import Path
import shutil
import runpy
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
CLI = ROOT / ".lake/build/bin/noctium"
TARGET = runpy.run_path(str(ROOT / "scripts/cargo_target.py"))["use_checkout_target"](ROOT)
HOST = TARGET / "debug/noctium-replay"
CONSTRAINTS = {"assert", "constrain_bits", "constrain_eq", "constrain_to_boolean"}
SUITES = ["examples/SharedPrice", "examples/Token", "tests/DishonestProver",
          "tests/ReplayCollections", "tests/ReplayPrivate"]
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
    recorder.write_text(f'#!/bin/sh\nif [ "$1" = replay ]; then cat > "{calls}"; fi\n')
    recorder.chmod(0o755)
    path = run("lake", "env", "printenv", "LEAN_PATH").stdout.strip()
    tests = (ROOT / suite / "Tests.lean").read_text()
    paths = " ".join(json.dumps(str(path)) for path in (bundle, recorder))
    runner = f"#eval Noctium.Testing.run tests {paths}"
    result = run("lake", "env", "env", f"LEAN_PATH={work}:{path}", "lean", "--stdin",
                 input=f"{tests}\n{runner}\n")
    assert result.returncode == 0, result.stdout + result.stderr
    accepted = [call for call in json.loads(calls.read_text()) if not call["refused"]]
    for call in accepted:
        call.pop("wallet", None)
        call.pop("walletAfter", None)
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


def main():
    implied = json.loads(IMPLIED.read_text())
    scratch = ROOT / "build/experiments"
    scratch.mkdir(exist_ok=True, parents=True)
    wrong = []
    with TemporaryDirectory(dir=scratch) as directory:
        for suite in sys.argv[1:] or SUITES:
            rows = sweep(suite, directory)
            caught = [name for name, faults in rows if faults]
            print(f"{suite}: {len(caught)} of {len(rows)} removed constraints caught")
            for name, faults in rows:
                reason = faults[0] if faults else implied[suite].get(name, "NOT CAUGHT")
                print(f"  {name}: {reason}")
            missed = {name for name, faults in rows if not faults}
            wrong += [(suite, name) for name in missed ^ implied[suite].keys()]
    assert not wrong, wrong


if __name__ == "__main__":
    main()
