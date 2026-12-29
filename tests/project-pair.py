import json
import os
import runpy
import subprocess
import tempfile
from pathlib import Path

from refused import refused


def redacted(text, rows):
    for row in rows:
        for side, names in (("left", ["opening", "secret"]), ("right", ["secret", "sender", "receiver", "amount"])):
            inputs = row[side].get("visit", {}).get("inputs", {})
            for name in names:
                value = inputs.get(name)
                if isinstance(value, dict):
                    raw = bytes(map(int, value["values"]))
                    markers = (raw.hex(), json.dumps(list(raw)), json.dumps(list(raw), separators=(",", ":")))
                else:
                    markers = [value] if value and len(value) >= 8 else []
                if any(marker in text for marker in markers):
                    raise AssertionError("private pair input reached output")


def run(*args, trace=None, reject=None, env=None, private=None):
    result = subprocess.run(args, env=env, input=trace, capture_output=True, text=True)
    if private:
        redacted(result.stdout + result.stderr, private)
    if reject is None:
        if result.returncode:
            raise AssertionError(result.stderr + result.stdout[:300])
    elif not refused(result) or reject not in result.stdout:
        raise AssertionError((reject, result.returncode, result.stdout[:300]))
    return result.stdout


def main():
    root = Path(__file__).resolve().parents[1]
    runner = runpy.run_path(str(root / "scripts/cargo_target.py"))["use_checkout_target"](root) / "debug/noctium-replay"
    run("lake", "build", "Noctium.Testing.Pair")
    scratch = Path("build/experiments")
    scratch.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=scratch) as directory:
        run(".lake/build/bin/noctium", "compile", "tests/PairContracts.lean", "--output", directory)
        run(runner, "check-replay", directory, reject="operation claimcontractcall")
        module = Path(directory) / "tests/PairContracts.olean"
        module.parent.mkdir()
        run("lake", "env", "lean", "-o", module, "tests/PairContracts.lean")
        search = run("lake", "env", "printenv", "LEAN_PATH").strip()
        env = dict(os.environ, LEAN_PATH=directory + os.pathsep + search)
        traces = run("lean", "--run", "tests/PairReplay.lean", env=env).splitlines()
        labels = ["missing", "target", "selector", "amount", "direction", "opening",
                  "duplicate", "balance", "parent"]
        errors = ["RealCallsSubsetCheckFailure"] * 6 + [
            "ClaimedCallsUniquenessFailure", "circuit assertion", "circuit assertion"]
        for label, trace, error in zip(labels, traces, errors, strict=True):
            original = json.loads(trace)
            output = run(runner, "internal-pair", directory, trace=trace, private=original)
            assert output.strip() == f"internal pair replay: accepted, {error}, accepted", output
            print(label, output.strip())
            rows = json.loads(trace)
            rows[1]["expected"] = "accepted"
            run(runner, "internal-pair", directory, trace=json.dumps(rows), reject="pair refusal mismatch")

        def corrupt(index, path, value, reason):
            rows = json.loads(traces[index])
            node = rows
            for key in path[:-1]:
                node = node[key]
            node[path[-1]] = value
            run(runner, "internal-pair", directory, trace=json.dumps(rows), reject=reason)

        first, refused, retry = json.loads(traces[3])
        for side in ("left", "right"):
            corrupt(3, [1, side, "before"], first[side]["before"], "pair starting state")
            corrupt(3, [1, side, "committed"], refused[side]["visit"]["after"], "pair commit mismatch")
            corrupt(3, [2, side, "before"], refused[side]["visit"]["after"], "pair starting state")
            corrupt(3, [1, side, "visit", "after"], retry[side]["before"], "pair candidate mismatch")
        corrupt(1, [1, "seconds"], 99, "pair clock moved backwards")
        corrupt(1, [1, "seconds"], 109, "failed pair candidate")
        corrupt(3, [1, "opening"], "0", "invalid child opening")
        corrupt(7, [1, "expected"], "unmatched claim", "pair refusal mismatch")
        corrupt(7, [1, "right", "visit", "inputs", "amount"], "invalid", "pair 2")
        corrupt(6, [1, "left", "visit", "claims", 1, "sequence"], 0, "source and query claims differ")
        corrupt(6, [1, "left", "visit", "claims", 1, "fields", 0], "13", "source and query claims differ")
        rows = json.loads(traces[7])
        rows[1]["right"]["visit"]["inputs"]["amount"] = "3751827031"
        rows[1]["opening"] = "619473285"
        output = run(runner, "internal-pair", directory, "--changes",
                     trace=json.dumps(rows), private=rows)
        assert "409 refused by circuit, 27 refused by ledger, 16 agree with source, 3 not tried" in output, output
        assert "valid other pair: parent.amount and child.amount" in output, output
        assert "child.starting balances (source evaluation unavailable)" in output, output
        assert "NOT TRIED: child.amount" in output, output
        print(output.strip())
        print("pair trace checks passed")


if __name__ == "__main__":
    main()
