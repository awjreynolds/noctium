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

EVERYTHING = re.compile(
    r"lean-toolchain|lakefile\.lean|midnight-releases\.json|profiles/.*|\.github/workflows/.*"
    r"|(?:.*/)?(?:(?:Cargo|package|package-lock|uv|lake-manifest)\.(?:toml|json|lock)|[\w.-]+\.lock"
    r"|rust-toolchain(?:\.toml)?|tsconfig[\w.-]*\.json|pyproject\.toml|ruff\.toml|sgconfig\.yml"
    r"|\.gitattributes|\.gitignore|\.gitmodules|\.cargo/.*)"
    r"|scripts/(?:noctium-dev-env\.sh|cargo-target\.sh|cargo_target\.py|evidence-(?:graph|keep)\.json"
    r"|evidence-steps\.sh|refresh-evidence\.py|evidence_\w+\.py|impact\.py|run-[^/]*|rehearse-quick[^/]*|pull_request_steps\.py"
    r"|check-(?:unrun-lean\.py|lean\.sh|source\.sh|runtime-suites\.py)|replay-native-220\.py|native_preflight\.py"
    r"|proofs/(?:pin_review\.py|reviewed-inputs\.json))|tests/lean-expected-failures\.json")
LIBRARY = re.compile(r"Noctium/.*\.lean")
PROSE = re.compile(r".*\.md|(?:site|docs)/.*\.(?:txt|svg|png)")
COMPILER = re.compile(r"Noctium/.*\.lean|Noctium(?:Main)?\.lean")
RUNTIME = re.compile(r"runtime/(?:src|include)/.*")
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
PRODUCT = re.compile(r"\$work/\.\./(R[\w-]+)\.current(?:/([\w./@-]+))?")
FIXTURE = re.compile(r"NOCTIUM_REPLAY_FIXTURE|NOCTIUM_TYPED_WITNESS_BUNDLE")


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


def full_reason(root, changed, reached):
    """Return why a change must run everything, or "". The one rule for the refresh steps and for every test level.

    reached holds the changed paths that a check of the caller really reads, not those that only an always-run
    check covers. The rule reads no graph.
    """
    for name in sorted(changed):
        if EVERYTHING.fullmatch(name):
            return f"{name} decides what every check does"
    for name in sorted(changed - reached):
        if not (root / name).is_file():
            return f"{name} is gone, so nothing says who read it"
        if not PROSE.fullmatch(name) and not LIBRARY.fullmatch(name):
            return f"no rule covers {name}"
    return ""


def reached(root, changed):
    """Return why every step must run, or "", and the changed paths that reach each step without its parents."""
    graph = json.loads((root / evidence_pins.GRAPH).read_bytes())
    checks = direct(root, changed)
    full = full_reason(root, changed, set().union(*checks.values()) if checks else set())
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


def before(graph, name):
    found, waiting = set(), {name}
    while waiting:
        waiting = {parent for step in waiting for parent in graph[step]["after"]} - found
        found |= waiting
    return found


def producers(graph, bodies, name):
    """Return the earlier steps whose tools or products a step uses. In doubt it uses them."""
    earlier, body = before(graph, name), bodies.get(name, "")
    named = {step for step, _ in PRODUCT.findall(body)} | ({"R5"} if FIXTURE.search(body) else set())
    return {step for step in earlier if graph[step].get("tools") or step in named
            or step in graph[name]["after"] and graph[step].get("products")}


def choose(graph, order, wanted, limit, bodies=None):
    """Pick the shortest steps that fit the limit with all producers they use. Whole-repository steps come last."""
    bodies = bodies or {}
    chosen, why = [], {name: obstacle(name, graph[name], limit) for name in wanted}
    left = limit
    ready = (name for name in wanted if not why[name])
    for name in sorted(ready, key=lambda step: (whole(step), seconds(graph[step]))):
        needs, waiting = set(), {name}
        while waiting:
            waiting = set().union(*(producers(graph, bodies, step) for step in waiting)) - needs
            needs |= waiting
        needs -= set(chosen)
        if blocked := [f"{step} ({text})" for step in sorted(needs) if (text := obstacle(step, graph[step], limit))]:
            why[name] = f"needs {', '.join(blocked)}"
            continue
        cost = sum(seconds(graph[step]) for step in {*needs, name})
        if left is not None and cost > left:
            why[name] = f"needs {cost:.0f} s with its producers, {left:.0f} s remain"
            continue
        chosen += [*needs, name]
        left = left if left is None else left - cost
    return sorted(set(chosen), key=order.index), why


def known_time(node):
    text = str(node.get("seconds", ""))
    if not re.search(r"\d", text):
        return "-"
    return f"{seconds(node):.0f}" + (" estimate" if "estimate" in text else "")


def show(graph, full, checks, chosen, why):
    """Print one row for each reached step and for each producer that runs with it."""
    direct_steps = {name.removeprefix("step:"): sorted(names) for name, names in checks.items()}
    if full:
        print(f"Every step is reached: {full}")
    print("step\tseconds\there\treached by")
    for name in graph:
        if name in direct_steps or name in chosen:
            names = direct_steps.get(name, ["producer of a chosen step"])
            text = ", ".join(names[:4]) + (f" and {len(names) - 4} more" if len(names) > 4 else "")
            print(name, known_time(graph[name]), "runs" if name in chosen else why.get(name) or "not chosen", text,
                  sep="\t")
    if rest := sorted(later(graph, direct_steps) - set(chosen)):
        print(f"{len(rest)} later steps read their results: {' '.join(rest)}")


def show_pins(pins, chosen_pins):
    """Print every affected pin, whether it fits or not."""
    print("pin step\tstate\tfile\theld by\tdigest")
    for (holder, path), digests in sorted(chosen_pins.items()):
        for digest in sorted(digests):
            fault = pins.wrong.get((holder, path, digest))
            print(pins.steps.owner(holder, path), fault.state if fault else "fits", path, holder, digest[:12], sep="\t")


def affected(pins, changed):
    found = {key: set(digests) for key, digests in pins.bound.items() if changed & set(key)}
    for holder, path, digest in pins.wrong:
        if changed & {holder, path}:
            found.setdefault((holder, path), set()).add(digest)
    return found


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


def snapshot(root, names):
    return {name: evidence_pins.sha((root / name).read_bytes()) if (root / name).is_file() else None for name in names}


class Runs:
    """Run chosen steps on a clean checkout, under one deadline, without touching what an earlier step wrote."""

    def __init__(self, refresh, graph, overlap, helpers, limit, bodies):
        self.refresh, self.graph, self.overlap, self.helpers = refresh, graph, overlap, helpers
        self.root, self.bodies, self.states = refresh["ROOT"], bodies, {}
        self.folder = self.root / "build/experiments/evidence-touch"
        self.ended = time.monotonic() + limit if limit is not None else None
        self.kept = {}

    def prevented(self, name):
        if failed := sorted(step for step in producers(self.graph, self.bodies, name)
                            if self.states.get(step) != "PASS"):
            return f"needs {', '.join(failed)}, which did not pass here"
        if self.kept and "tree" in self.graph[name].get("overlap", ("tree",)):
            return f"needs a clean tree, first commit {len(self.kept)} renewed files"
        if self.ended is not None and self.ended - time.monotonic() <= 0:
            return "the time limit is over"
        return ""

    def step(self, name):
        node, work = self.graph[name] | {"light": True}, self.folder / f"{name}.run"
        work.mkdir()
        command, env = self.refresh["step_command"](name, node, self.helpers, work, self.refresh["Board"](self.overlap))
        head, before, began = self.refresh["git"]("rev-parse", "HEAD"), self.refresh["changed"](), time.monotonic()
        log = work / "step.log"
        code = launch(command, self.root, env, log, None if self.ended is None else max(0.001, self.ended - began))
        spent = round(time.monotonic() - began)
        written = self.refresh["changed"]() - before | {
            path for path, digest in snapshot(self.root, self.kept).items() if digest != evidence_pins.sha(self.kept[path])}
        state, detail = self.judge(name, code, work, spent, written)
        self.keep(written, set(node["outputs"]) | set(node.get("prepare", ())))
        if state == "PASS":
            (self.folder / f"{name}.current").symlink_to(work.name)
            digest = evidence_pins.sha(log.read_bytes())
            self.refresh["save"](self.folder / f"{name}.json", {
                "proofHead": head, "log": str(log.relative_to(self.folder)), "sha256": digest,
                "pass": evidence_pins.pass_receipt(name, head, digest)})
        return state, spent, f"{detail}, see {log}"

    def keep(self, written, allowed):
        """Remember declared writes and put back the bytes of an earlier step that this one had no right to change."""
        for path in written:
            file = self.root / path
            if path in allowed and file.is_file():
                self.kept[path] = file.read_bytes()
            elif path in self.kept:
                file.write_bytes(self.kept[path])

    def judge(self, name, code, work, spent, written):
        node, lines = self.graph[name], (work / "step.log").read_bytes().splitlines()
        reviews = list((work / "review-pins").glob("*.diff"))
        if foreign := sorted(written - set(node["outputs"]) - set(node.get("prepare", ()))):
            return "FAILED", f"undeclared writes {foreign[:3]}"
        if code is None:
            return "STOPPED", f"the time limit ended after {spent} s"
        if code == 78 or reviews:
            return "REVIEW", f"{len(reviews)} differences to read"
        if code or lines[-1:] != [f"completed {name}".encode()]:
            detail = lines[-1].decode(errors="replace")[:200] if lines else "no output"
            absent = [p for p in node["after"] if self.graph[p]["outputs"] and self.states.get(p) != "PASS"]
            return "FAILED", detail + (f" (the records of {', '.join(absent)} were not renewed here)" if absent else "")
        return "PASS", f"{len(written)} files renewed"

    def run(self, chosen):
        """Return 1 after a failure or a step that could not start, 78 after a review stop."""
        if dirty := sorted(self.refresh["changed"]()):
            raise ValueError(f"commit your edits first, a step can write into {dirty[0]} and {len(dirty) - 1} other "
                             "changed files. --list runs nothing")
        shutil.rmtree(self.folder, ignore_errors=True)
        self.folder.mkdir(parents=True)
        self.refresh["step_command"].__globals__["STATE"] = self.folder
        for name in chosen:
            why = self.prevented(name)
            state, spent, detail = ("NOT RUN", 0, why) if why else self.step(name)
            self.states[name] = state
            print(name, state, spent, detail, sep="\t", flush=True)
        found = set(self.states.values()) - {"PASS"}
        return 0 if not found else 78 if found == {"REVIEW"} else 1


def touched(refresh, graph, order, overlap, helpers, base, limit, only, listing):
    """Show what the change since base reaches, then run what fits in the limit."""
    root, bodies = refresh["ROOT"], commands((refresh["ROOT"] / evidence_pins.DRIVER).read_text())
    pins = evidence_pins.scan(root, base)
    if only:
        if only not in graph:
            raise ValueError(f"unknown step {only}")
        limit, full, checks = None, "", {"step:" + only: set()}
        rows = {key: digests for key, digests in pins.bound.items() if pins.steps.owner(*key) == only}
        for holder, path, digest in pins.wrong:
            if pins.wrong[holder, path, digest].step == only:
                rows.setdefault((holder, path), set()).add(digest)
    else:
        changed = changed_since(root, base)
        full, checks = reached(root, changed)
        rows = affected(pins, changed)
        for key in rows:
            checks.setdefault("step:" + pins.steps.owner(*key), set()).update(changed & set(key))
    wanted = {name.removeprefix("step:") for name in checks} & graph.keys()
    chosen, why = choose(graph, order, wanted, limit, bodies)
    show(graph, full, checks, chosen, why)
    show_pins(pins, rows)
    if only and not chosen:
        raise ValueError(f"{only}: {why[only]}")
    return 0 if listing or not chosen else Runs(refresh, graph, overlap, helpers, limit, bodies).run(chosen)
