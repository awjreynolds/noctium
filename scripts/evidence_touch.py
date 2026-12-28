"""Name the refresh steps and pins that a change reaches, and run the short ones on the author's machine."""
from collections import defaultdict
import json
import os
from pathlib import Path
import re
import shutil
import signal
import subprocess
import time

import evidence_pins
from evidence_overlap import CODE, WORDS, Reads, commands, seconds
from evidence_resources import inventory

EVERYTHING = re.compile(r"lean-toolchain|lakefile\.lean|lake-manifest\.json|midnight-releases\.json|profiles/.*"
                        r"|\.github/workflows/.*|scripts/(?:evidence-graph\.json|evidence-steps\.sh"
                        r"|refresh-evidence\.py|evidence_\w+\.py|noctium-dev-env\.sh|cargo-target\.sh"
                        r"|proofs/(?:pin_review\.py|reviewed-inputs\.json))")
COMPILER = re.compile(r"Noctium/.*|Noctium(?:Main)?\.lean")
RUNTIME = re.compile(r"runtime/(?:src/.*|Cargo\.(?:toml|lock)|\.cargo/.*)")
READS = {
    "R2": re.compile(r"Main\.lean|tests/.*\.lean|runtime/tests/(?:.*\.rs|fixtures/.*)"),
    "R6-b": re.compile(r"scripts/proof_replay\.py"),
    "R6-i0": re.compile(r"sdk/(?:node|web)/tests/.*|tests/test_private_pair_finality\.py"),
    "R6-i4": re.compile(r"proofs/SDKScalar\w+\.lean|tests/WitnessSource\.lean"),
    "R7-c": re.compile(r"tests/compact/\w+\.compact"),
    "R7-c2": re.compile(r"tests/compact/\w+\.compact"),
    "R9d-claim": re.compile(r"scripts/record-pins/private-claim\.json"),
    "R11-pins": re.compile(r"scripts/record-pins/live-receipts\.json"),
}
NOTHING = re.compile(r"(?!)")


def whole(step):
    return step in ("R4", "R12-list") or step.startswith("R16-")


def paths(root, *args):
    return {name for name in evidence_pins.git(root, *args, "-z").decode().split("\0") if name}


def changed_since(root, base):
    return (paths(root, "diff", "--name-only", "--no-renames", "--merge-base", base)
            | paths(root, "ls-files", "--others", "--exclude-standard"))


def direct(root, changed):
    """Return the changed paths that the programs, names and declarations of each step reach."""
    graph = json.loads((root / evidence_pins.GRAPH).read_bytes())
    driver = (root / evidence_pins.DRIVER).read_text()
    files = sorted(paths(root, "ls-files") | {name for name in changed if (root / name).is_file()})
    reads, tools, bodies = Reads(root, graph, driver, files), inventory(root, driver, files), commands(driver)
    checks, words = defaultdict(set), {}
    for step, node in graph.items():
        read = reads.closure(step)
        for file in read - words.keys():
            words[file] = set(WORDS.findall(reads.files[file]))
        named = set(WORDS.findall(bodies[step])).union(*(words[file] for file in read))
        for name in changed:
            if (name in read or name in node["outputs"] or READS.get(step, NOTHING).fullmatch(name)
                    or not name.endswith(CODE) and Path(name).name in named
                    or COMPILER.fullmatch(name) and ("lake" in tools[step] or "$compiler" in bodies[step])
                    or RUNTIME.fullmatch(name) and "cargo" in tools[step]):
                checks["step:" + step].add(name)
    return checks


def reached(root, changed):
    """Return why every step must run, or "", and the changed paths that reach each step without its parents."""
    graph = json.loads((root / evidence_pins.GRAPH).read_bytes())
    checks = direct(root, changed)
    full = next((f"{name} decides what every step does" for name in sorted(changed) if EVERYTHING.fullmatch(name)), "")
    known = set().union(*checks.values()) if checks else set()
    if unknown := sorted(name for name in changed - known if not name.endswith(".md")):
        full = full or f"no rule covers {unknown[0]}"
    if changed:
        for step in graph:
            if full or whole(step):
                checks["step:" + step] |= changed
    return full, dict(checks)


def later(graph, steps):
    found, waiting = set(), set(steps)
    while waiting:
        waiting = {name for name, node in graph.items() if waiting & set(node["after"])} - found - set(steps)
        found |= waiting
    return found


def obstacle(name, node, limit):
    if node.get("not_run"):
        return f"not run by decision: {node['not_run']}"
    if node.get("port"):
        return "ledger run, left to the refresh"
    if node.get("measures"):
        return "measurement, left to the refresh"
    if missing := [key for key in node.get("requires", ()) if not os.environ.get(key)]:
        return "needs " + ", ".join(missing)
    if not re.search(r"\d", str(node.get("seconds", ""))):
        return "no measured time"
    if limit is not None and seconds(node) > limit:
        return f"longer than {limit:.0f} s"
    return ""


def choose(graph, order, wanted, limit):
    """Pick the shortest steps that fit the limit with the parents they read. Whole-repository steps come last."""
    chosen, why = [], {name: obstacle(name, graph[name], limit) for name in wanted}
    left = limit
    ready = (name for name in wanted if not why[name])
    for name in sorted(ready, key=lambda step: (whole(step), seconds(graph[step]))):
        needs = [p for p in graph[name]["after"] if graph[p].get("products") and p not in chosen]
        if blocked := [p for p in needs if why.get(p, obstacle(p, graph[p], limit)) or [
                q for q in graph[p]["after"] if graph[q].get("products") and q not in chosen]]:
            why[name] = f"needs the products of {', '.join(blocked)}"
            continue
        cost = sum(seconds(graph[step]) for step in [*needs, name])
        if left is not None and cost > left:
            why[name] = f"does not fit in the {left:.0f} s that remain"
            continue
        chosen += [*needs, name]
        left = left if left is None else left - cost
    return sorted(set(chosen), key=order.index), why


def show(graph, full, checks, pins, chosen, why):
    direct = {name.removeprefix("step:"): sorted(names) for name, names in checks.items()}
    for pin in pins:
        direct.setdefault(pin.step, [])
    if full:
        print(f"Every step is reached: {full}")
    print("step\tseconds\there\treached by")
    for name in graph:
        if name in direct:
            names = direct[name]
            stale = [f"pin {pin.holder}#{pin.path}" for pin in pins if pin.step == name]
            text = ", ".join([*stale[:3], *names[:3]]) + (f" and {len(stale[3:]) + len(names[3:])} more"
                                                         if len(stale) > 3 or len(names) > 3 else "")
            time_known = f"{seconds(graph[name]):.0f}" if re.search(r"\d", str(graph[name].get("seconds", ""))) else "-"
            print(name, time_known, "runs" if name in chosen else why.get(name) or "not chosen", text, sep="\t")
    if rest := sorted(later(graph, direct)):
        print(f"{len(rest)} later steps read their results: {' '.join(rest)}")
    return direct


def launch(command, root, env, log, limit):
    with log.open("wb") as stream:
        run = subprocess.Popen(command, cwd=root, env=env, stdout=stream, stderr=subprocess.STDOUT,
                               start_new_session=True)
        try:
            return run.wait(timeout=limit)
        except BaseException as stop:
            os.killpg(run.pid, signal.SIGKILL)
            run.wait()
            if isinstance(stop, subprocess.TimeoutExpired):
                return None
            raise


def run_steps(refresh, graph, chosen, overlap, helpers, limit):
    """Run the chosen steps in order under one time limit. Return 1 after a failure, 78 after a review stop."""
    root, folder = refresh["ROOT"], refresh["ROOT"] / "build/experiments/evidence-touch"
    shutil.rmtree(folder, ignore_errors=True)
    folder.mkdir(parents=True)
    refresh["step_command"].__globals__["STATE"] = folder
    ended, dirty, worst = time.monotonic() + limit if limit else None, set(), 0
    for name in chosen:
        node = graph[name] | {"light": True}
        if dirty and "tree" in node.get("overlap", ("tree",)):
            print(name, "NOT RUN", 0, f"needs a clean tree, first commit {len(dirty)} renewed files", sep="\t")
            worst = worst or 1
            continue
        work = folder / f"{name}.run"
        work.mkdir()
        board = refresh["Board"](overlap)
        command, env = refresh["step_command"](name, node, helpers, work, board)
        before, began = refresh["changed"](), time.monotonic()
        code = launch(command, root, env, work / "step.log", max(1, ended - began) if ended else None)
        spent = round(time.monotonic() - began)
        lines = (work / "step.log").read_bytes().splitlines()
        written = refresh["changed"]() - before
        dirty |= written
        reviews = list((work / "review-pins").glob("*.diff"))
        foreign = sorted(written - set(node["outputs"]) - set(node.get("prepare", ())))
        if foreign:
            state, detail = "FAILED", f"undeclared writes {foreign[:3]}"
        elif code is None:
            state, detail = "STOPPED", f"the time limit ended after {spent} s"
        elif code == 78 or reviews:
            state, detail = "REVIEW", f"{len(reviews)} differences to read"
        elif code or lines[-1:] != [f"completed {name}".encode()]:
            state, detail = "FAILED", lines[-1].decode(errors="replace")[:200] if lines else "no output"
            if absent := [p for p in graph[name]["after"] if graph[p]["outputs"] and p not in chosen]:
                detail += f" (the records of {', '.join(absent)} were not renewed here)"
        else:
            state, detail = "PASS", f"{len(written)} files renewed"
            (folder / f"{name}.current").symlink_to(work.name)
        print(name, state, spent, f"{detail}, see {work / 'step.log'}", sep="\t", flush=True)
        worst = {"PASS": worst, "REVIEW": worst or 78}.get(state, 1)
    return worst


def touched(refresh, graph, order, overlap, helpers, base, limit, only, listing):
    """Show what the change since base reaches, then run what fits in the limit."""
    root = refresh["ROOT"]
    pins, _ = evidence_pins.scan(root)
    if only:
        if only not in graph:
            raise ValueError(f"unknown step {only}")
        limit, full, checks = None, "", {"step:" + only: set()}
        pins = [pin for pin in pins if pin.step == only]
    else:
        changed = changed_since(root, base)
        full, checks = reached(root, changed)
        pins = [pin for pin in pins if pin.path in changed or pin.holder in changed]
    wanted = {name.removeprefix("step:") for name in checks} | {pin.step for pin in pins}
    chosen, why = choose(graph, order, wanted, limit)
    show(graph, full, checks, pins, chosen, why)
    if only and not chosen:
        raise ValueError(f"{only}: {why[only]}")
    return 0 if listing or not chosen else run_steps(refresh, graph, chosen, overlap, helpers, limit)
