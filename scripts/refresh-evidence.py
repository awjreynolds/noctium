#!/usr/bin/env python3
import argparse
from concurrent.futures import ThreadPoolExecutor, as_completed
from contextlib import contextmanager
import fcntl
from graphlib import TopologicalSorter
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
import time

sys.dont_write_bytecode = True
from paused_hosts import paused

ROOT = Path(__file__).resolve().parents[1]
GRAPH = ROOT / "scripts/evidence-graph.json"
DRIVER = ROOT / "scripts/evidence-steps.sh"
STATE = ROOT / "build/experiments/evidence-refresh"
GIB = 1024 ** 3


def sha(data):
    return hashlib.sha256(data).hexdigest()


def digest(value):
    return sha(json.dumps(value, sort_keys=True).encode())


def git(*args):
    return subprocess.check_output(["git", *args], cwd=ROOT, text=True).strip()


def slots(free):
    return 3 if free >= 70 * GIB else int(free >= 60 * GIB)


def dependency_order(graph):
    return tuple(TopologicalSorter({k: v["after"] for k, v in graph.items()}).static_order())


def validate(graph, commands):
    if not graph or graph.keys() != commands:
        raise ValueError(f"unmatched steps: {graph.keys() ^ commands}")
    owned = set()
    for name, node in graph.items():
        if not re.fullmatch(r"R[0-9A-Za-z-]+", name) or set(node["after"]) - graph.keys():
            raise ValueError(f"{name}: invalid dependency")
        if "not_run" in node and not str(node["not_run"]).strip():
            raise ValueError(f"{name}: a step that is not run needs a reason")
        if "prepare" in node and (name != "R11" or node["prepare"] != ["docs/compatibility/native-220.json"]
                                  or not set(node["prepare"]) <= set(graph["R12"]["outputs"])
                                  or "R11" not in graph["R12"]["after"]):
            raise ValueError(f"{name}: unapproved preparation")
        for output in node["outputs"]:
            path = Path(output)
            if (path.is_absolute() or ".." in path.parts or str(path) != output or
                    output in owned or paused(output) or not (ROOT / path).is_file()):
                raise ValueError(f"{name}: unsafe, absent, paused or duplicate output {output}")
            owned.add(output)
    return dependency_order(graph)


def open_checks(graph, order):
    found = {}
    for name in order:
        parents = graph[name]["after"]
        found[name] = sorted({p for p in parents if graph[p].get("not_run")}.union(
            *(found[p] for p in parents)))
    return found


def paths_digest(paths):
    return digest([(p, sha((ROOT / p).read_bytes())) for p in sorted(paths)])


def product_digest(folder, names):
    inventory = {}
    for name in names:
        path = folder / name
        files = [path] if path.is_file() else sorted(f for f in path.rglob("*") if f.is_file())
        if not files:
            raise ValueError(f"missing product: {name}")
        for file in files:
            with file.open("rb") as stream:
                inventory[str(file.relative_to(folder))] = hashlib.file_digest(stream, "sha256").hexdigest()
    return digest(inventory)


def external_inputs(node):
    fields = {}
    for name in node.get("requires", []) + node.get("review_inputs", []):
        value = os.environ.get(name)
        if value and value.startswith("/") and Path(value).is_dir():
            value = product_digest(Path(value), ["."])
        elif value and value.startswith("/") and Path(value).is_file():
            with Path(value).open("rb") as stream:
                value = hashlib.file_digest(stream, "sha256").hexdigest()
        fields[name] = value
    return digest(fields)


def sources(graph):
    generated = {p for node in graph.values() for p in node["outputs"]}
    names = set(git("ls-files").splitlines()) - generated
    return paths_digest(p for p in names if not paused(p) and (ROOT / p).is_file())


def fingerprint(node, source, upstream):
    return digest([os.environ.get("NOCTIUM_REFRESH_SESSION"), source, node, external_inputs(node),
                   {key: upstream[key] for key in node["after"]}])


def save(path, data):
    temp = path.with_suffix(".tmp")
    temp.write_text(json.dumps(data, indent=2) + "\n")
    temp.replace(path)


def reason(path, key, output, products=(), tools=()):
    if not path.is_file():
        return "no completed check"
    try:
        saved = json.loads(path.read_bytes())
        if saved["inputs"] != key:
            return "inputs or dependency changed"
        if saved["outputs"] != output:
            return "output changed"
        log = path.parent / saved["log"]
        if log.parent.parent != path.parent or log.parent.resolve() != path.with_suffix(".current").resolve():
            return "missing working directory"
        if tools and product_digest(ROOT, tools) != saved["tools"]:
            return "build tool changed"
        if products and product_digest(log.parent, products) != saved["products"]:
            return "working files changed"
        if not log.is_file() or sha(log.read_bytes()) != saved["sha256"]:
            return "missing or changed check log"
    except (OSError, ValueError, TypeError, KeyError):
        return "invalid checkpoint"
    return ""


def pick(ready, graph, capacity):
    chosen = []
    heavy = 0
    for name in ready:
        node = graph[name]
        if not node.get("light") and heavy >= capacity:
            continue
        if node["outputs"] or node.get("port") or node.get("exclusive"):
            if not chosen:
                return [name]
            continue
        if len(chosen) < 4:
            chosen.append(name)
            heavy += not node.get("light")
    return chosen


def changed():
    return set(git("diff", "--name-only", "HEAD").splitlines()) | set(
        git("ls-files", "--others", "--exclude-standard").splitlines())


def quarantine(work, outputs, revision):
    if outputs and git("rev-parse", "HEAD") == revision:
        partial = changed().intersection(outputs)
        for name in partial:
            file = ROOT / name
            if file.is_file() and not file.is_symlink():
                backup = work / "partial" / name
                backup.parent.mkdir(parents=True, exist_ok=True)
                shutil.copy2(file, backup)
            elif file.exists() or file.is_symlink():
                raise ValueError(f"inspect unexpected output {name}")
        if partial:
            git("restore", "--worktree", "--source", revision, "--", *sorted(partial))


def run_step(name, node, helpers, key, still_open=()):
    if node.get("not_run"):
        raise ValueError(f"{name} is not run by decision and cannot pass")
    began = time.monotonic()
    work = Path(tempfile.mkdtemp(prefix=name + ".", dir=STATE))
    log = work / "step.log"
    command = ["bash", str(DRIVER), name, str(work), str(helpers), *node["outputs"]]
    env = os.environ | {"PYTHONDONTWRITEBYTECODE": "1"}
    env.pop("NOCTIUM_REFRESH_PROGRESS", None)
    if "port" in node:
        command = [sys.executable, str(helpers / "ledger.py"), *command]
        env["LEDGER_PORT"] = str(node["port"])
    if not node.get("light"):
        command = [sys.executable, str(helpers / "heavy.py"), *command]
    pending = STATE / (name + ".pending")
    if node.get("port"):
        if pending.exists():
            return "REVIEW", f"interrupted ledger work: inspect {pending}", 0
        pending.write_text(str(log) + "\n")
    allowed = node["outputs"] + node.get("prepare", [])
    revision = git("rev-parse", "HEAD")
    with log.open("wb") as stream:
        result = subprocess.run(command, cwd=ROOT, stdout=stream, stderr=subprocess.STDOUT, env=env)
    seconds = round(time.monotonic() - began, 2)
    raw = log.read_bytes()
    for line in raw.decode(errors="replace").splitlines():
        if "run reused, made on compiler " in line:
            print(line, flush=True)
    if result.returncode == 78:
        pending.unlink(missing_ok=True)
    if result.returncode or not raw.splitlines() or raw.splitlines()[-1] != f"completed {name}".encode():
        quarantine(work, allowed, revision)
        return ("REVIEW" if result.returncode == 78 else "FAILED", str(log), seconds)
    if git("rev-parse", "HEAD") != revision:
        return "FAILED", f"HEAD changed during step, inspect {log}", seconds
    try:
        products = product_digest(work, node.get("products", ()))
        tools = product_digest(ROOT, node.get("tools", ()))
    except (ValueError, OSError):
        quarantine(work, allowed, revision)
        raise
    updates = changed()
    if updates - set(allowed):
        return "FAILED", f"undeclared changes {sorted(updates)[:3]} see {log}", seconds
    if updates:
        git("diff", "--check", "HEAD", "--", *sorted(updates))
        git("commit", "--only", "-m", f"Refresh checked evidence for {name}", "--", *sorted(updates))
    alias = STATE / (name + ".current")
    link = work / "link"
    link.symlink_to(work.name)
    link.replace(alias)
    save(STATE / (name + ".json"), dict(inputs=key, outputs=paths_digest(node["outputs"]),
         log=str(log.relative_to(STATE)), sha256=sha(raw), products=products, tools=tools, seconds=seconds,
         open=list(still_open)))
    pending.unlink(missing_ok=True)
    return "PASS", str(log), seconds


def record_progress(name, result, plan, still_open=()):
    if not plan and (path := os.getenv("NOCTIUM_REFRESH_PROGRESS")):
        stamp = subprocess.check_output(["date", "-u", "+%FT%TZ"], text=True).strip()
        with Path(path).open("a") as stream:
            print(stamp, name, result[0], result[2] if result[2] != "-" else 0,
                  *(f"open:{step}" for step in still_open), file=stream)


def schedule(graph, order, source, helpers, plan):
    results, upstream = {}, {}
    still_open = open_checks(graph, order)
    pending = list(order)
    while pending:
        todo = {}
        for name in list(pending):
            node = graph[name]
            if any(p not in results for p in node["after"]):
                continue
            failed = [p for p in node["after"] if results[p][0] not in ("PASS", "SKIP", "PLAN", "NOT_RUN")]
            if node.get("not_run"):
                if (STATE / (name + ".json")).exists():
                    results[name] = ("FAILED", "a step that is not run has a completed check", "-")
                else:
                    results[name] = ("NOT_RUN", node["not_run"], "-")
                    upstream[name] = digest(["not run", node["not_run"]])
            elif failed:
                results[name] = ("BLOCKED", ", ".join(failed), "-")
            else:
                key = fingerprint(node, source, upstream)
                current = paths_digest(node["outputs"])
                why = reason(STATE / (name + ".json"), key, current, node.get("products", ()),
                             node.get("tools", ()))
                if node.get("port") or node.get("review"):
                    why = why or ("recheck binary and run inputs" if node.get("port") else "verify independent review")
                if plan and any(results[p][0] == "PLAN" for p in node["after"]):
                    why = why or "conditional on fresh parent outputs"
                upstream[name] = current if node["outputs"] else key
                missing = [k for k in node.get("requires", []) if not os.environ.get(k)]
                if plan:
                    missing.extend(k for k in node.get("review_inputs", []) if not os.environ.get(k))
                if missing:
                    why = "needs " + ", ".join(missing)
                if not why:
                    results[name] = ("SKIP", "inputs, outputs and check log match", "-")
                elif plan:
                    results[name] = ("PLAN", why + ("; review required" if node.get("review") else ""),
                                     node.get("seconds", "-"))
                elif missing:
                    results[name] = ("REVIEW", why, "-")
                else:
                    todo[name] = key
                    continue
            record_progress(name, results[name], plan, still_open[name])
            pending.remove(name)
        if not todo:
            continue
        priority = ("R9b", "R4", "R7-a", "R7-b", "R7-c", "R7-c2", "R12")
        ready = sorted(todo, key=lambda key: priority.index(key) if key in priority else len(priority))
        chosen = pick(ready, graph, slots(shutil.disk_usage(ROOT).free))
        if not chosen or changed():
            for name in todo:
                results[name] = ("BLOCKED", "uncommitted changes" if chosen else "below 60 GiB", "-")
                record_progress(name, results[name], plan, still_open[name])
                pending.remove(name)
            continue
        with ThreadPoolExecutor(max_workers=len(chosen)) as pool:
            jobs = {pool.submit(run_step, n, graph[n], helpers, todo[n], still_open[n]): n for n in chosen}
            for job in as_completed(jobs):
                name = jobs[job]
                try:
                    results[name] = job.result()
                except (ValueError, OSError, subprocess.SubprocessError) as error:
                    results[name] = ("FAILED", str(error), "-")
                if results[name][0] == "PASS" and graph[name]["outputs"]:
                    upstream[name] = paths_digest(graph[name]["outputs"])
                record_progress(name, results[name], plan, still_open[name])
                pending.remove(name)
    print("step\tstatus\tseconds\treason or log")
    for name in order:
        status, detail, seconds = results[name]
        if still_open[name]:
            detail += "; stays open: " + ", ".join(still_open[name])
        print(name, status, seconds, detail, sep="\t")
    return int(not plan and any(r[0] in ("FAILED", "BLOCKED", "REVIEW", "NOT_RUN") for r in results.values()))


@contextmanager
def exclusive():
    STATE.mkdir(parents=True, exist_ok=True)
    with (STATE / "lock").open("a") as handle:
        fcntl.flock(handle, fcntl.LOCK_EX | fcntl.LOCK_NB)
        yield


def main():
    parser = argparse.ArgumentParser(description="Refresh local evidence in dependency order")
    parser.add_argument("--plan", action="store_true", help="show decisions without writing or running checks")
    args = parser.parse_args()
    graph = json.loads(GRAPH.read_bytes())
    order = validate(graph, set(re.findall(r"^  (R[\w-]+)\)", DRIVER.read_text(), re.M)))
    helpers = Path(git("rev-parse", "--path-format=absolute", "--git-common-dir")).parent / ".lake"
    if args.plan:
        print(f"Heavy slots available by disk: {slots(shutil.disk_usage(ROOT).free)}. Times are historical.")
        return schedule(graph, order, sources(graph), helpers, True)
    with exclusive():
        if changed():
            raise ValueError("start or resume from a clean local commit")
        return schedule(graph, order, sources(graph), helpers, False)


if __name__ == "__main__":
    try:
        sys.exit(main())
    except (ValueError, OSError, subprocess.SubprocessError) as problem:
        sys.exit(str(problem))
