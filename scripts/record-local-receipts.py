"""Repeat the local checks behind the C, Swift and version receipts of the native rows.

Every check runs in an empty state directory with its own Cargo target. A receipt is written only
when its check passed, and it names each program by the digest of the file that ran.
"""
import argparse
import datetime
import json
import os
from pathlib import Path
import runpy
import shutil
import subprocess
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parent))
from paused_hosts import active

ROOT = Path(__file__).resolve().parents[1]
STATE = ROOT / "build/native-220/local"
RECIPES = ROOT / "docs/compatibility/native-local-recipes.json"
COMPILER = ROOT / ".lake/build/bin/noctium"
PROFILE = "midnight-ledger-10-zkir-4.0.0-rc.2"


def load_replay():
    """Load the replay with the state directory and Cargo target of these checks alone."""
    os.environ["NATIVE220_STATE"] = str(STATE)
    replay = runpy.run_path(str(ROOT / "scripts/replay-native-220.py"))
    replay["own_cargo_target"]()
    return replay


def empty_state():
    """Remove earlier results, so that no earlier pass or program can stand in for this run."""
    if STATE.exists():
        shutil.rmtree(STATE)
    STATE.mkdir(parents=True)
    # The pinned Compact tools are inputs. The replay compares them with their digests.
    (STATE / "compact").symlink_to(Path("../compact"))


def named_program(replay, target):
    """Return the program that the replay built for a named Rust test."""
    targets = ["--lib"] if target == "--lib" else ["--test", target]
    return Path(replay["programs_for"](replay["BUILD_OPTIONS"], targets)[target]["path"])


def run_check(replay, runner, check):
    """Run a check and return its log and the programs that it started."""
    if check in runner.inventory.recipes["scripts"]:
        step = replay["load_step"](runner.script(check))
        log = (STATE / step["log"]).read_text()
        started = replay["receipt_programs"](check, log)
        programs = [ROOT / path for path in started or ()]
        passed = step["ok"] and started is not None
    else:
        _, step = runner.named_test(check)
        programs = [named_program(replay, step["target"])]
        passed = step["ok"] and [result for name, result in step["tests"].items()
                                 if name.split("::")[-1] == check] == ["ok"]
    if not passed:
        raise replay["ReplayError"](f"{check} failed; see {STATE / step['log']}")
    return programs


def compact_record(replay, runner):
    """Identify the Compact compiler by what it reports and by its program.

    `compactc` is a shell script. The compiler is the file `compactc.bin` beside it.
    """
    script = Path(runner.external["COMPACTC"])
    version = subprocess.run([script, "--version"], capture_output=True, text=True, check=True)
    return {"version": version.stdout.strip(),
            "sha256": {name: replay["digest_path"](script.with_name(name))
                       for name in ("compactc", "compactc.bin")}}


def artifact_record(replay, recipe):
    """Name the circuit and plan that the current compiler emits for each entrypoint."""
    step, _ = replay["emit"](recipe["emit"], recipe["roles"])
    if not step["ok"]:
        raise replay["ReplayError"](f"{recipe['emit']} did not compile; see {step['log']}")
    return {entry.split(".")[-1]: {"circuitSha256": step["files"][f"{entry}.zkir"],
                                   "impactPlanSha256": step["files"][f"{entry}.impact.json"]}
            for entry in recipe["entries"]}


def receipt(replay, runner, recipe, check, revision):
    """Run one check and describe what ran."""
    programs = [COMPILER, *run_check(replay, runner, check)]
    source = {"source": [recipe["emit"]]} if "emit" in recipe else {}
    artifacts = {"artifacts": artifact_record(replay, recipe)} if "emit" in recipe else {}
    comparison = {"comparison": "Compact JavaScript, without proof and without ledger"} \
        if check == "event_assertion_rollback" else {}
    return {
        "schemaVersion": 2, **source, **comparison, "scope": recipe["scope"], "target": PROFILE,
        "revision": revision, "recordedOn": datetime.date.today().isoformat(),
        "check": check, "outcome": "passed", "compact": compact_record(replay, runner),
        "programs": {os.path.relpath(path, ROOT): replay["digest_path"](path)
                     for path in programs},
        "sourceSha256": {name: replay["digest_path"](ROOT / name) for name in recipe["files"]},
        **artifacts}


def record(recipes):
    """Repeat the chosen checks on one unchanged, committed checkout."""
    replay = load_replay()
    revision = replay["committed_revision"](recipes.keys())
    empty_state()
    inventory = replay["Inventory"]()
    values = {}
    with tempfile.TemporaryDirectory(dir=STATE, prefix="scratch-") as scratch:
        runner = replay["Runner"](inventory, Path(scratch))
        for name, recipe in recipes.items():
            check = inventory.recipes["receiptChecks"][name]
            values[name] = receipt(replay, runner, recipe, check, revision)
            print(f"passed {name}", flush=True)
    if replay["committed_revision"](recipes.keys()) != revision:
        raise replay["ReplayError"]("the checkout changed during the checks")
    for name, value in values.items():
        replay["write_json"](ROOT / name, value)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("receipts", nargs="*", help="receipt paths; active checks by default")
    recipes = json.loads(RECIPES.read_bytes())
    wanted = parser.parse_args().receipts or list(active(recipes))
    if missing := set(wanted) - recipes.keys():
        sys.exit(f"no local recipe for {sorted(missing)}")
    record({name: recipes[name] for name in recipes if name in wanted})


if __name__ == "__main__":
    main()
