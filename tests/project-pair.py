import json
import os
import runpy
import subprocess
import tempfile
from pathlib import Path

from refused import refused


def run(*args, trace=None, reject=None, env=None):
    result = subprocess.run(args, env=env, input=trace, capture_output=True, text=True)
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
            output = run(runner, "internal-pair", directory, trace=trace)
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
        print("pair trace checks passed")


if __name__ == "__main__":
    main()
