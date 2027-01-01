#!/usr/bin/env python3
import argparse
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from contextlib import contextmanager, nullcontext
import fcntl
from functools import cache
from graphlib import TopologicalSorter
import hashlib
import json
import os
from pathlib import Path
import re
import runpy
import shutil
import subprocess
import sys
import tempfile
import time

sys.dont_write_bytecode = True
from cargo_target import check_runtime_profile
from evidence_overlap import (LEDGER_SLOTS, SANDBOX, SHARED, Board, Overlap, Quiet, Reads, fits,
                              heavy_slots, remaining, tools)
from live_inputs import LIVE_PIN, check_order
from evidence_resources import inspect_graph, inventory
from evidence_start import report, start, writer_of
from evidence_hosted import problem as hosted_problem, row_of as hosted_row
from evidence_pins import Pins, pass_receipt
from evidence_touch import touched
from paused_hosts import paused
from record_pins import OWNERS as RECORDS, validate_producers, verify_products
from proof_replay import OWNERS

ROOT = Path(__file__).resolve().parents[1]
GRAPH = ROOT / "scripts/evidence-graph.json"
DRIVER = ROOT / "scripts/evidence-steps.sh"
STATE = ROOT / "build/experiments/evidence-refresh"


def sha(data):
    return hashlib.sha256(data).hexdigest()


def digest(value):
    return sha(json.dumps(value, sort_keys=True).encode())


def git(*args):
    return subprocess.check_output(["git", *args], cwd=ROOT, text=True).strip()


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
        if set(node.get("overlap", ())) - {"tree", "lake", *SHARED} or (
                "overlap" in node and (node.get("exclusive") or node.get("measures"))):
            raise ValueError(f"{name}: invalid overlap")
        if "prepare" in node:
            allowed = {"R11": ("R12", "docs/compatibility/native-220.json"),
                       "R12": ("R16-pending", "docs/compatibility/native-220.md")}
            owner, path = allowed.get(name, (None, None))
            if (not owner or node["prepare"] != [path] or path not in graph[owner]["outputs"]
                    or name not in graph[owner]["after"]):
                raise ValueError(f"{name}: unapproved preparation")
        if name == "R16-site" and node["outputs"] != ["site/native-counts.json", "site/reviewed.json"]:
            raise ValueError("unexpected site output")
        for output in node["outputs"]:
            path = Path(output)
            if (path.is_absolute() or ".." in path.parts or str(path) != output or
                    output in owned or paused(output) or not (ROOT / path).is_file()):
                raise ValueError(f"{name}: unsafe, absent, paused or duplicate output {output}")
            owned.add(output)
    validate_producers(graph)
    order = dependency_order(graph)
    if "R9b" in graph:
        check_order(ROOT, graph, order)
    return order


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


def restart_source():
    files = {}
    for path in git("ls-files", "-z").split("\0"):
        if path:
            source = ROOT / path
            if source.is_symlink() or not source.is_file():
                raise ValueError(f"unqualified restart source: {path}")
            files[path] = sha(source.read_bytes())
    inventory = sha((json.dumps(files, sort_keys=True, separators=(",", ":")) + "\n").encode())
    return ":".join([git("rev-parse", "HEAD"), git("rev-parse", "HEAD^{tree}"), inventory])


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


def proof_passes(board):
    head = git("rev-parse", "HEAD")
    passed = {}
    for step, (node, source, upstream) in board.proof_steps.items():
        key = fingerprint(node, source, upstream)
        path = STATE / (step + ".json")
        if reason(path, key, paths_digest(node["outputs"]), node.get("products", ()), node.get("tools", ())):
            continue
        saved = json.loads(path.read_bytes())
        if (saved.get("proofHead") == head and saved.get("proofs")
                and saved.get("session") == digest(os.getenv("NOCTIUM_REFRESH_SESSION"))):
            passed[step] = dict(work=str((STATE / saved["log"]).parent), checks=saved["proofs"],
                                key=key, log=saved["sha256"], head=head)
    return passed


def reviewed_rows(board, work):
    path = Path(os.environ["NATIVE_REVIEWS"])
    data = path.read_bytes()
    if path.is_symlink() or board.native_review != (git("rev-parse", "HEAD"), sha(data)):
        raise ValueError("native review differs from this round's R15")
    (work / "reviews.tsv").write_bytes(data)


def require_deployment(board):
    deployment = board.writer_passes.get("R9d-deployment")
    if (not deployment or deployment["open"]
            or (STATE / "R9d-deployment.current").resolve() != STATE / deployment["work"]
            or paths_digest(json.loads(GRAPH.read_bytes())["R9d-deployment"]["outputs"]) != deployment["outputs"]):
        raise ValueError("rerun R9d-deployment before the claim replay")


def bounded_result(board):
    """Return the run of R9d-Bounded that stands for this round, made here or hosted."""
    if row := board.hosted.get("R9d-Bounded"):
        return {"hosted": row}
    if "R9d-Bounded" not in board.writer_passes:
        raise ValueError("Foundation requires a passed R9d-Bounded from this round, or its hosted run")
    return board.writer_passes["R9d-Bounded"]


def step_command(name, node, helpers, work, board):
    if name == "R9d-Private-claim":
        require_deployment(board)
    outputs = [path for path in node["outputs"] if name != "R9b" or path != LIVE_PIN]
    command = ["bash", str(DRIVER), name, str(work), str(helpers), *outputs]
    if name == "R12":
        reviewed_rows(board, work)
    if name == "R6-j":
        save(work / "passes.json", proof_passes(board))
    env = os.environ | {"PYTHONDONTWRITEBYTECODE": "1", "GIT_OPTIONAL_LOCKS": "0"}
    if name == "R6-a":
        env["NOCTIUM_BOUNDED_PASS"] = json.dumps(bounded_result(board), sort_keys=True)
    if name == "R16-pending":
        raw = (json.dumps(board.writer_passes, indent=2) + "\n").encode()
        (work / "writers.json").write_bytes(raw)
        env["NOCTIUM_PENDING_WRITERS"] = sha(raw)
    env.pop("NOCTIUM_REFRESH_PROGRESS", None)
    env.pop("NOCTIUM_R4_ALONE", None)
    if name == "R4" and node.get("exclusive") and not (board.running.keys() - {name}):
        env["NOCTIUM_R4_ALONE"] = "1"
    if board.overlap and board.overlap.shares(name):
        tools(work / "tools", ROOT, board.overlap.graph, STATE / "lake.lock")
        env["PATH"] = f"{work / 'tools'}{os.pathsep}{env['PATH']}"
        profile = work / "sandbox.sb"
        profile.write_text(board.overlap.profile(name, ROOT))
        command = [str(SANDBOX), "-f", str(profile), *command]
    if "port" in node and name != "R9b":
        command = [sys.executable, str(helpers / "ledger.py"), *command]
        env["LEDGER_PORT"] = str(node["port"])
    if not node.get("light"):
        command = [sys.executable, str(helpers / "heavy.py"), *command]
    return command, env


def accept(name, node, key, work, seconds, still_open, board, start_head=None):
    allowed = node["outputs"] + node.get("prepare", [])
    log = work / "step.log"
    products = product_digest(work, node.get("products", ()))
    built = product_digest(ROOT, node.get("tools", ()))
    updates = changed()
    fault = board.judge(name, git("rev-parse", "HEAD"), updates, work / "tools/tree-reads")
    if node.get("compares") and (written := sorted(updates.intersection(node["outputs"]))):
        fault = fault or f"changed records that it only compares: {written[:3]}"
    if fault:
        quarantine(work, allowed, board.head)
        return "FAILED", f"{fault}, see {log}", seconds
    verify_products(name, ROOT)
    if name == "R9d-deployment":
        from review_claim_deployment import verify_result as verify_deployment
        verify_deployment(work)
    if name == "R15":
        board.native_review = start_head, (work / "reviews.sha256").read_text().strip()
    if name == "R12" and board.native_review != (start_head, sha((work / "reviews.tsv").read_bytes())):
        raise ValueError("native review changed during rebind")
    if name == "R9d-Private-claim":
        from review_claim_workload import verify_result as verify_claim
        require_deployment(board)
        verify_claim(work, start_head, allowed)
    if name == "R6-a":
        from review_foundation_profiles import verify_result as verify_profiles
        verify_profiles(work, start_head, allowed, bounded_result(board))
    if name in ("R8-rebuild", "R8-write"):
        scalar = runpy.run_path(str(ROOT / "scripts/review_scalar_records.py"))
        scalar["verify_result"](name, work, start_head, allowed)
    if name == "R16-site":
        from review_site_counts import verify_result as verify_site
        verify_site(work, start_head, allowed)
    if name == "R16-pending":
        from reconcile_pending import verify_result
        verify_result(work, board.writer_passes, board.head)
    if updates := updates.intersection(allowed):
        git("diff", "--check", "HEAD", "--", *sorted(updates))
        git("commit", "--only", "-m", f"Refresh checked evidence for {name}", "--", *sorted(updates))
        board.head = git("rev-parse", "HEAD")
    alias = STATE / (name + ".current")
    link = work / "link"
    link.symlink_to(work.name)
    link.replace(alias)
    log_digest = sha(log.read_bytes())
    save(STATE / (name + ".json"), dict({"pass": pass_receipt(name, start_head, log_digest)},
         inputs=key, outputs=paths_digest(node["outputs"]),
         log=str(log.relative_to(STATE)), sha256=log_digest, products=products, tools=built,
         seconds=seconds, open=list(still_open), proofHead=start_head,
         session=digest(os.getenv("NOCTIUM_REFRESH_SESSION")),
         proofs={p.name: sha(p.read_bytes()) for p in work.glob("*.proof.json")}))
    if node["outputs"]:
        board.writer_passes[name] = dict(work=work.name, inputs=key, outputs=paths_digest(node["outputs"]),
                                         log=sha(log.read_bytes()), open=list(still_open),
                                         prepared={p: sha((ROOT / p).read_bytes()) for p in node.get("prepare", [])})
        if name == "R9d-Bounded":
            board.writer_passes[name]["proofHead"] = start_head
    return "PASS", str(log), seconds


def execute(name, node, helpers, key, still_open, board):
    began = time.monotonic()
    marker = STATE / f"{name}.{key}.review"
    resume = name == "R9d-deployment" and marker.exists()
    if resume:
        from review_claim_deployment import resume_work
        work = resume_work(marker)
        node = {k: v for k, v in node.items() if k != "port"}
    else:
        work = Path(tempfile.mkdtemp(prefix=name + ".", dir=STATE))
    log = work / "step.log"
    start_head = board.head
    command, env = step_command(name, node, helpers, work, board)
    env.pop("NOCTIUM_RESUME_DEPLOYMENT", None)
    if resume:
        env["NOCTIUM_RESUME_DEPLOYMENT"] = "1"
    pending = STATE / (name + ".pending")
    if node.get("port"):
        if pending.exists():
            return "REVIEW", f"interrupted ledger work: inspect {pending}", 0
        pending.write_text(str(log) + "\n")
    allowed = node["outputs"] + node.get("prepare", [])
    try:
        with log.open("ab" if resume else "wb") as stream, Quiet(helpers / "heavy-slots") if node.get("measures") else nullcontext():
            result = subprocess.run(command, cwd=ROOT, stdout=stream, stderr=subprocess.STDOUT, env=env)
        seconds = round(time.monotonic() - began, 2)
        lines = log.read_bytes().splitlines()
        for line in lines:
            if b"run reused, made on compiler " in line:
                print(line.decode(errors="replace"), flush=True)
        reviews = sorted((work / "review-pins").glob("*.diff"))
        for review in reviews:
            print(review.read_text(), flush=True)
        proposal = work / "review-pins/proposed.patch"
        if proposal.is_file():
            print(f"REVIEW proposed pin changes {proposal}", flush=True)
        request = work / "review-pins/request.json"
        if name == "R9d-deployment" and result.returncode == 78 and request.is_file() and not resume:
            save(marker, dict(work=work.name, request=sha(request.read_bytes())))
        if result.returncode == 78 or reviews:
            pending.unlink(missing_ok=True)
        if reviews or result.returncode or not lines or lines[-1] != f"completed {name}".encode():
            with board.lock:
                quarantine(work, allowed, board.head)
            if (name == "R15" and result.returncode == 78 and not reviews
                    and lines[-1:] == [b"R15 timed out waiting for native row review"]):
                return "REVIEW", f"native review timeout: {log}", seconds
            return ("REVIEW" if reviews or result.returncode == 78 else "FAILED", str(log), seconds)
        with board.lock:
            if name == "R9d-deployment" and (not resume or resume_work(marker) != work):
                raise ValueError("source identity")
            found = accept(name, node, key, work, seconds, still_open, board, start_head)
    except (ValueError, OSError, subprocess.SubprocessError):
        with board.lock:
            quarantine(work, allowed, board.head)
        raise
    if found[0] == "PASS":
        if resume:
            marker.unlink()
        pending.unlink(missing_ok=True)
    return found


def run_step(name, node, helpers, key, still_open=(), board=None):
    if node.get("not_run"):
        raise ValueError(f"{name} is not run by decision and cannot pass")
    board = board or Board()
    if name not in board.running:
        board.start(name, node, git("rev-parse", "HEAD"))
    try:
        return execute(name, node, helpers, key, still_open, board)
    finally:
        board.stop(name)


def record_progress(name, result, plan, still_open=()):
    if not plan and (path := os.getenv("NOCTIUM_REFRESH_PROGRESS")):
        stamp = subprocess.check_output(["date", "-u", "+%FT%TZ"], text=True).strip()
        with Path(path).open("a") as stream:
            print(stamp, name, result[0], result[2] if result[2] != "-" else 0,
                  *(f"open:{step}" for step in still_open), file=stream)


class Refresh:
    def __init__(self, graph, order, source, helpers, plan, overlap):
        self.graph, self.order, self.source = graph, order, source
        self.helpers, self.plan = helpers, plan
        self.results, self.upstream, self.ready, self.jobs = {}, {}, {}, {}
        self.still_open = open_checks(graph, order)
        self.chain = remaining(graph, order)
        self.board = Board(overlap)

    def settle(self, name, result):
        if (result[0] in ("PASS", "SKIP") and os.getenv("NOCTIUM_REFRESH_SESSION")
                and name in {owner for owner, _ in OWNERS.values()}):
            node = self.graph[name]
            self.board.proof_steps[name] = node, self.source, self.upstream.copy()
        self.results[name] = result
        self.ready.pop(name, None)
        record_progress(name, result, self.plan, self.still_open[name])

    def not_run(self, name):
        reason_not_run = self.graph[name]["not_run"]
        if (STATE / (name + ".json")).exists():
            return "FAILED", "a step that is not run has a completed check", "-"
        self.upstream[name] = digest(["not run", reason_not_run])
        return "NOT_RUN", reason_not_run, "-"

    def decide(self, name):
        node = self.graph[name]
        failed = [p for p in node["after"] if self.results[p][0] not in ("PASS", "SKIP", "PLAN", "NOT_RUN")]
        if node.get("not_run"):
            return self.not_run(name)
        if (name == "R16-pending" and failed == ["R12"] and self.results["R12"][:2] == ("BLOCKED", "R15")
                and self.results["R15"][0] == "REVIEW" and self.results["R15"][1].startswith("native review timeout: ")
                and self.results["R13"][0] == "NOT_RUN"):
            self.upstream["R12"] = digest(["blocked by native review", self.upstream["R15"]])
            for step in ("R16-pending", "R16-site", "R16-review", "R16-quick"):
                self.still_open[step] = sorted(set(self.still_open[step]) | {"R12", "R15"})
        elif failed:
            return "BLOCKED", ", ".join(failed), "-"
        if (row := hosted_row(ROOT, name)) and not hosted_problem(ROOT, name, row) and Pins(ROOT).verified(name):
            self.board.hosted[name] = row
            self.upstream[name] = paths_digest(node["outputs"])
            return "SKIP", f"hosted run {row['hosted']['run']} at {row['commit']}, no input changed since", "-"
        key = fingerprint(node, self.source, self.upstream)
        current = paths_digest(node["outputs"])
        why = reason(STATE / (name + ".json"), key, current, node.get("products", ()), node.get("tools", ()))
        same_session = os.environ.get("NOCTIUM_REFRESH_SESSION")
        if name == "R15":
            why = "review this round of native rows"
        if name == "R12":
            why = "rebind this round of reviewed native rows"
        if name == "R16-pending":
            why = "review this round of writer results"
        if name == "R6-j":
            why = "revalidate proof reads"
        if not same_session and (node.get("port") or node.get("review")):
            why = why or ("recheck binary and run inputs" if node.get("port") else "verify independent review")
        if self.plan and any(self.results[p][0] == "PLAN" for p in node["after"]):
            why = why or "conditional on fresh parent outputs"
        self.upstream[name] = current if node["outputs"] else key
        wanted = node.get("requires", []) + (node.get("review_inputs", []) if self.plan else [])
        if missing := [k for k in wanted if not os.environ.get(k)]:
            why = "needs " + ", ".join(missing)
        if not why:
            return "SKIP", "inputs, outputs and check log match", "-"
        if self.plan:
            return ("PLAN", why + ("; review required" if node.get("review") else ""), node.get("seconds", "-"))
        if missing:
            return "REVIEW", why, "-"
        if name == "R9d-Private-claim" and "R9d-deployment" not in self.board.writer_passes:
            return "BLOCKED", "rerun R9d-deployment before the claim replay", "-"
        self.ready[name] = key
        return None

    def advance(self):
        moved = True
        while moved:
            moved = False
            for name in self.order:
                if name in self.results or name in self.ready or name in self.jobs.values() or any(
                        p not in self.results for p in self.graph[name]["after"]):
                    continue
                if result := self.decide(name):
                    self.settle(name, result)
                    moved = True

    def start(self, pool):
        capacity = heavy_slots(shutil.disk_usage(ROOT).free)
        with self.board.lock:
            if changed() - self.board.allowed():
                return "uncommitted changes"
            for name in sorted(self.ready, key=lambda key: -self.chain[key]):
                node = self.graph[name]
                if fits(name, node, self.board.running, capacity, self.board.overlap):
                    self.board.start(name, node, git("rev-parse", "HEAD"))
                    self.jobs[pool.submit(run_step, name, node, self.helpers, self.ready.pop(name),
                                          self.still_open[name], self.board)] = name
        return "below 60 GiB"

    def finish(self, job):
        name = self.jobs.pop(job)
        try:
            result = job.result()
        except (ValueError, OSError, subprocess.SubprocessError) as error:
            result = ("FAILED", str(error), "-")
        self.board.stop(name)
        if result[0] == "PASS" and self.graph[name]["outputs"]:
            self.upstream[name] = paths_digest(self.graph[name]["outputs"])
        self.settle(name, result)

    def run(self):
        with ThreadPoolExecutor(max_workers=max(8, LEDGER_SLOTS)) as pool:
            while len(self.results) < len(self.graph):
                self.advance()
                stopped = self.start(pool) if self.ready else ""
                if self.jobs:
                    for job in wait(self.jobs, return_when=FIRST_COMPLETED).done:
                        self.finish(job)
                else:
                    for name in list(self.ready):
                        self.settle(name, ("BLOCKED", stopped, "-"))


def overlap_of(graph):
    return Overlap(graph, cache(Reads(ROOT, graph, DRIVER.read_text(), git("ls-files").splitlines()).owners))


def schedule(graph, order, source, helpers, plan, overlap=None):
    refresh = Refresh(graph, order, source, helpers, plan, overlap or Overlap(graph, lambda name: set(graph)))
    refresh.run()
    results = refresh.results
    print("step\tstatus\tseconds\treason or log")
    for name in order:
        status, detail, seconds = results[name]
        if refresh.still_open[name]:
            detail += "; stays open: " + ", ".join(refresh.still_open[name])
        print(name, status, seconds, detail, sep="\t")
    return int(not plan and any(r[0] in ("FAILED", "BLOCKED", "REVIEW", "NOT_RUN") for r in results.values()))


@contextmanager
def exclusive():
    STATE.mkdir(parents=True, exist_ok=True)
    with (STATE / "lock").open("a") as handle:
        fcntl.flock(handle, fcntl.LOCK_EX | fcntl.LOCK_NB)
        yield


def helper_folder():
    return Path(git("rev-parse", "--path-format=absolute", "--git-common-dir")).parent / ".lake"


def dry_start():
    graph, driver = json.loads(GRAPH.read_bytes()), DRIVER.read_text()
    names = set(re.findall(r"^  (R[\w-]+)\)", driver, re.M))
    tools = inventory(ROOT, driver, git("ls-files").splitlines())
    structure = (validate, graph, names), (inspect_graph, ROOT, graph, driver)
    faults, stops = start(ROOT, graph, driver, structure, tools, helper_folder(), RECORDS,
                          writer_of(ROOT, graph, driver, git("ls-files").splitlines()))
    return report(graph, faults, stops)


def main():
    parser = argparse.ArgumentParser(description="Refresh local evidence in dependency order")
    parser.add_argument("--plan", action="store_true", help="show decisions without writing or running checks")
    parser.add_argument("--base", default="main", help="compare native inputs with the merge base of this revision")
    parser.add_argument("--dry", action="store_true", help="start every step without its work and name each fault")
    parser.add_argument("--touched", metavar="BASE", help="name the steps and pins that the change since BASE reaches, "
                        "then run the short ones")
    parser.add_argument("--limit", type=float, default=300, help="seconds for all steps of --touched together")
    parser.add_argument("--step", help="with --touched, run only this step without a limit")
    parser.add_argument("--list", action="store_true", help="with --touched, run nothing")
    args = parser.parse_args()
    check_runtime_profile()
    if args.dry:
        return dry_start()
    graph = json.loads(GRAPH.read_bytes())
    order = validate(graph, set(re.findall(r"^  (R[\w-]+)\)", DRIVER.read_text(), re.M)))
    inspect_graph(ROOT, graph, DRIVER.read_text())
    helpers = helper_folder()
    if args.touched:
        os.environ["NOCTIUM_SDK_RESTART"] = restart_source()
        with exclusive():
            return touched(globals(), graph, order, overlap_of(graph), helpers, args.touched, args.limit,
                           args.step, args.list)
    if args.plan:
        os.environ["NOCTIUM_SDK_RESTART"] = restart_source()
        print(f"Heavy slots available by disk: {heavy_slots(shutil.disk_usage(ROOT).free)}. Times are historical.")
        return schedule(graph, order, sources(graph), helpers, True)
    with exclusive():
        if changed():
            raise ValueError("start or resume from a clean local commit")
        subprocess.run([sys.executable, str(helpers / "heavy.py"), sys.executable, "-B",
                        "scripts/native_preflight.py", "--base", args.base], cwd=ROOT, check=True)
        os.environ["NOCTIUM_SDK_RESTART"] = restart_source()
        return schedule(graph, order, sources(graph), helpers, False, overlap_of(graph))


if __name__ == "__main__":
    try:
        sys.exit(main())
    except (ValueError, OSError, subprocess.SubprocessError) as problem:
        sys.exit(str(problem))
