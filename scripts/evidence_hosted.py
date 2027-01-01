#!/usr/bin/env python3
"""Take the record of a hosted long check as the run of an evidence step.

GitHub says which run made an artifact and what its digest is. The repository keeps the artifact byte for byte,
and each later check reads it again without a network. A change of an input after the run opens the step again.
"""
import ast
from dataclasses import dataclass
import hashlib
import io
import json
import os
from pathlib import Path
import re
import runpy
import subprocess
import sys
import tempfile
import zipfile

ROOT = Path(__file__).resolve().parents[1]
RUNS = "docs/compatibility/pin-runs.json"
WORKFLOW = ".github/workflows/long-checks.yml"
CHECKS = "scripts/long-checks.py"
LARGEST = 2**20
FIELDS = {"commit", "pins", "hosted"}
SOURCE_FIELDS = {"suite", "run", "attempt", "workflow", "workflowCommit", "artifact", "sha256"}
COMMIT = re.compile(r"[0-9a-f]{40}")
UPLOADED = re.compile(r"SHA256 digest of uploaded artifact is ([0-9a-f]{64})\s*$", re.M)
COMPILER = ("Noctium", "Noctium.lean", "NoctiumMain.lean", "lakefile.lean", "lake-manifest.json", "lean-toolchain")
RUNTIME = ("runtime/src", "runtime/include", "runtime/Cargo.toml", "runtime/Cargo.lock",
           "runtime/rust-toolchain.toml", "profiles")
PROGRAMS = (".py", ".sh", ".mjs")
CATALOGUES = {"scripts/record_pins.py", "scripts/proofs/reviewed-inputs.json", "scripts/proofs/reviewed-emissions.json",
              "scripts/evidence_pins.py"}
PROGRAM = re.compile(r"[\w.-]+\.(?:py|sh|mjs)\b")
IMPORTED = re.compile(r"^\s*(?:from|import) ([\w., ]+)", re.M)
NAMED = re.compile(r"(?:[\w.-]+/)+[\w.-]+\.\w+")
TESTED = re.compile(r"""--test["',\s]+(\w+)""")
INCLUDED = re.compile(r'"([\w./-]+\.\w+)"')
DECLARED = re.compile(r"^\s*(?:pub )?mod (\w+);", re.M)
MODULES = re.compile(r"^(?:public )?(?:meta )?import (.+)$", re.M)


@dataclass(frozen=True)
class Hosted:
    """The suite that runs a step, the program that checks its record and the function in it that made the record."""

    suite: str
    checker: str
    maker: str


STEPS = {"R9d-Bounded": Hosted("bounded-network", "scripts/proofs/bounded-trace.py", "join"),
         "R6-core": Hosted("core-promises", "scripts/proofs/step-run.py", "record"),
         "R6-i0": Hosted("scalar-review", "scripts/proofs/step-run.py", "record")}


def require(holds, reason):
    if not holds:
        raise ValueError(reason)


def git(root, *arguments):
    return subprocess.run(["git", *arguments], cwd=root, capture_output=True, check=True).stdout.decode()


def github(root, path):
    """Return what GitHub answers. Without an answer nothing is taken as checked."""
    try:
        done = subprocess.run(["gh", "api", path], cwd=root, capture_output=True, check=False)
    except FileNotFoundError:
        raise ValueError("a hosted run needs the program gh to ask GitHub") from None
    if done.returncode:
        raise ValueError(f"GitHub did not answer for {path}, so the hosted run is not checked: "
                         f"{done.stderr.decode(errors='replace').strip()}")
    return done.stdout


def kept(root, step):
    return root / "docs/compatibility/hosted-runs" / f"{step}.zip"


def row_of(root, step):
    """Return the recorded hosted run of a step, or None."""
    path = root / RUNS
    row = json.loads(path.read_bytes()).get(step) if path.is_file() else None
    return row if isinstance(row, dict) and "hosted" in row else None


def files_of(data, names):
    """Return the files of an artifact, which has to hold exactly these names."""
    try:
        with zipfile.ZipFile(io.BytesIO(data)) as archive:
            rows = archive.infolist()
            require(sorted(row.filename for row in rows) == sorted(names), "the artifact holds other files")
            require(sum(row.file_size for row in rows) <= LARGEST, "the artifact is too large")
            return {row.filename: json.loads(archive.read(row)) for row in rows}
    except (zipfile.BadZipFile, UnicodeDecodeError, json.JSONDecodeError) as error:
        raise ValueError(f"the artifact cannot be read: {error}") from None


def reached(name, text, files, named):
    """Return the files that one input names, by the rules of its language."""
    if name.endswith(PROGRAMS):
        words = set(PROGRAM.findall(text))
        words |= {f"{word}.py" for line in IMPORTED.findall(text) for word in re.findall(r"\w+", line)}
        found = {path for word in words for path in named.get(word, ()) if path.startswith("scripts/")}
        found |= {path for path in NAMED.findall(text) if path in files}
        return found | {path for test in TESTED.findall(text) if (path := f"runtime/tests/{test}.rs") in files}
    folder = os.path.dirname(name)
    if name.endswith(".rs"):
        paths = {os.path.normpath(os.path.join(folder, path)) for path in INCLUDED.findall(text)}
        modules = {path for path in files if path.startswith(f"{name.removesuffix('.rs')}/") and path.endswith(".rs")}
        paths |= {f"{folder}/{word}{end}" for word in DECLARED.findall(text) for end in (".rs", "/mod.rs")}
        return paths & files | modules
    if name.endswith(".lean"):
        paths = {word.replace(".", "/") + ".lean" for line in MODULES.findall(text) for word in line.split()}
        return (paths | {os.path.normpath(os.path.join(folder, path)) for path in paths}) & files
    return set()


def inputs(root, commands, outputs):
    """Return every file that the commands of a suite read, except the outputs of its step and the lists of pins.

    The program that reads the pins is left out too. A record has the state that it gives, and that is compared.
    """
    files = set(git(root, "ls-files", "-z").split("\0")) - {""}
    named = {}
    for name in files:
        named.setdefault(Path(name).name, set()).add(name)
    left = CATALOGUES | set(outputs)
    waiting, found = reached("commands.sh", "\n".join(commands), files, named) - left, set()
    while waiting:
        name = waiting.pop()
        found.add(name)
        if (root / name).is_file():
            waiting |= reached(name, (root / name).read_text(errors="replace"), files, named) - found - left
    return found


def changed_inputs(root, commit, commands, outputs):
    """Return the inputs that differ from the tested commit, also those that are gone."""
    changed = set(git(root, "diff", "--name-only", "--no-renames", "-z", commit).split("\0")) - {""}
    folders = tuple(f"{name}/" for name in (*COMPILER, *RUNTIME))
    broad = {name for name in changed if name in (*COMPILER, *RUNTIME) or name.startswith(folders)}
    return sorted(broad | changed & inputs(root, commands, outputs))


def check_form(step, row):
    require(step in STEPS, f"no hosted suite runs {step}")
    require(set(row) == FIELDS and isinstance(row["hosted"], dict) and set(row["hosted"]) == SOURCE_FIELDS,
            "the recorded run has other fields")
    source = row["hosted"]
    require(all(type(source[name]) is int and source[name] > 0 for name in ("run", "attempt", "artifact")),
            "the recorded run has no number")
    require(all(isinstance(value, str) and COMMIT.fullmatch(value) for value in (row["commit"], source["workflowCommit"])),
            "the recorded run names no commit")
    require(source["workflow"] == WORKFLOW and source["suite"] == STEPS[step].suite,
            "the recorded run is of another workflow or suite")


def check_history(root, *commits):
    for commit in commits:
        done = subprocess.run(["git", "merge-base", "--is-ancestor", commit, "HEAD"], cwd=root,
                              capture_output=True, check=False)
        require(done.returncode == 0, f"{commit} is not in the history of this checkout")


def record_in(root, step, data):
    """Return the record that the artifact of a step has."""
    checks, suite = runpy.run_path(str(root / CHECKS)), STEPS[step].suite
    return files_of(data, checks["files_of"](suite))[checks["EVIDENCE"][suite]]


def tested_pins(root, step, data):
    """Return the state of the pins that the run wrote down, or None when its record has none."""
    return record_in(root, step, data).get("pins")


def differing(root, record):
    """Return the files that the run wrote down and that have another digest now."""
    return {name for name, digest in record.get("files", {}).items()
            if not (root / name).is_file() or hashlib.sha256((root / name).read_bytes()).hexdigest() != digest}


def check_record(root, step, row, data, changed=()):
    """Return the record and the receipts of an artifact, or refuse bytes that this run did not give.

    After a change of an input only the run itself is judged. The present compiler and pins are not those of the run.
    """
    hosted, source = STEPS[step], row["hosted"]
    require(hashlib.sha256(data).hexdigest() == source["sha256"], "the kept artifact has another digest than the run")
    checks = runpy.run_path(str(root / CHECKS))
    files = files_of(data, checks["files_of"](hosted.suite))
    result, details = (files[name] for name in checks["RESULT_FILES"])
    record = files[checks["EVIDENCE"][hosted.suite]]
    if CHECKS not in changed and (wrong := checks["part_problems"](result, details, row["commit"], hosted.suite, 1)):
        raise ValueError("; ".join(wrong))
    require(result["commit"] == row["commit"] and details["workflowCommit"] == source["workflowCommit"],
            "the artifact names another commit of the workflow")
    require(isinstance(record, dict) and record.get("commit") == row["commit"], "the record is of another commit")
    checker = runpy.run_path(str(root / hosted.checker))
    if not changed:
        try:
            checker["check"](record, checker["compiler_digest"]())
        except SystemExit as error:
            raise ValueError(str(error)) from None
    return record, checker["RECEIPTS"]


def function(text, name):
    """Return the code of one function without its layout, or refuse a program that lacks it."""
    found = [ast.dump(node) for node in ast.parse(text).body if isinstance(node, ast.FunctionDef) and node.name == name]
    require(len(found) == 1, f"the program has no single function {name}")
    return found[0]


def check_maker(root, step, commit):
    """Refuse another way to make the record. The rest of the checker runs again on every check."""
    hosted = STEPS[step]
    before, now = git(root, "show", f"{commit}:{hosted.checker}"), (root / hosted.checker).read_text()
    require(function(before, hosted.maker) == function(now, hosted.maker),
            f"{hosted.maker} of {hosted.checker} changed after the run")


def commands_at(root, commit, suite):
    """Return the commands of a suite in the program of a commit."""
    with tempfile.TemporaryDirectory() as folder:
        path = Path(folder) / CHECKS
        path.parent.mkdir()
        path.write_text(git(root, "show", f"{commit}:{CHECKS}"))
        return runpy.run_path(str(path))["commands_of"](suite, 1)


def changed_since(root, step, row, data):
    """Return the inputs of a run that changed after it. The program that checks its record is not one of them."""
    record = record_in(root, step, data)
    require(isinstance(record, dict), "the record is no object")
    suite = STEPS[step].suite
    commands = runpy.run_path(str(root / CHECKS))["commands_of"](suite, 1)
    graph = json.loads((root / "scripts/evidence-graph.json").read_bytes())
    changed = {name for name in changed_inputs(root, row["commit"], commands, graph[step]["outputs"])
               if name != STEPS[step].checker} | differing(root, record)
    if commands != commands_at(root, row["hosted"]["workflowCommit"], suite):
        changed.add(CHECKS)
    return sorted(changed)


def first_change(root, commit, changed):
    """Return the first commit after a run that changed one of these files, and the file."""
    log = git(root, "--literal-pathspecs", "log", "-m", "--topo-order", "--reverse", "--no-renames", "--format=%x00%H",
              "--name-only", f"{commit}..HEAD", "--", *changed)
    for part in log.split("\0")[1:]:
        found, _, names = part.partition("\n")
        if named := sorted(set(names.split("\n")) & set(changed)):
            return found, named[0]
    return "", changed[0]


def opened_again(root, commit, changed):
    """Say since when a step counts as open again."""
    found, name = first_change(root, commit, changed)
    since = f"commit {found}" if found else "a change that is not committed"
    return f"the step counts as open again since {since}, first changed input {name}"


@dataclass(frozen=True)
class Judged:
    """What is wrong with a recorded run, and which inputs changed after a run that is in order."""

    fault: str = ""
    changed: tuple = ()


def judge(root, step, row):
    """Judge a recorded hosted run without a network. A changed input does not hide a fault."""
    try:
        check_form(step, row)
        check_history(root, row["commit"], row["hosted"]["workflowCommit"])
        check_maker(root, step, row["commit"])
        data = kept(root, step).read_bytes()
        changed = changed_since(root, step, row, data)
        record, receipts = check_record(root, step, row, data, changed)
        require(record.get("pins", row["pins"]) == row["pins"], "the recorded run has other pins than the artifact")
        for part, name in receipts.items():
            require(json.loads((root / name).read_bytes()) == record[part], f"{name} is not the record of the run")
    except (OSError, KeyError, TypeError, ValueError, subprocess.CalledProcessError) as error:
        return Judged(fault=f"hosted run of {step}: {error}")
    return Judged(changed=tuple(changed))


def problem(root, step, row):
    """Say why a recorded hosted run does not stand for this checkout, or return an empty text."""
    judged = judge(root, step, row)
    if judged.fault or not judged.changed:
        return judged.fault
    return f"hosted run of {step}: {opened_again(root, row['commit'], judged.changed)}"


def uploaded(root, suite, run, name):
    """Return the number and the digest of the artifact of a run. After its expiry the log of the job names them."""
    base = f"repos/{{owner}}/{{repo}}/actions/runs/{run}"
    rows = [row for row in json.loads(github(root, f"{base}/artifacts?per_page=100"))["artifacts"] if row["name"] == name]
    if rows:
        require(len(rows) == 1 and rows[0]["workflow_run"]["id"] == run, f"run {run} has no single artifact {name}")
        return rows[0]["id"], rows[0]["digest"].removeprefix("sha256:")
    jobs = [job for job in json.loads(github(root, f"{base}/jobs?per_page=100"))["jobs"] if job["name"] == f"{suite} 1 of 1"]
    require(len(jobs) == 1, f"run {run} has no single job of {suite}")
    log = github(root, f"repos/{{owner}}/{{repo}}/actions/jobs/{jobs[0]['id']}/logs").decode(errors="replace")
    digests, numbers = UPLOADED.findall(log), re.findall(r"Artifact ID is ([0-9]+)\s*$", log, re.M)
    require(len(digests) == len(numbers) == 1, f"the log of run {run} names no single artifact")
    return int(numbers[0]), digests[0]


def run_on_github(root, step, run):
    """Return what GitHub says about a run, or refuse a run that did not pass this suite from this repository."""
    suite = STEPS[step].suite
    seen = json.loads(github(root, f"repos/{{owner}}/{{repo}}/actions/runs/{run}"))
    require(seen["id"] == run and seen["path"].partition("@")[0] == WORKFLOW, f"run {run} is not a run of {WORKFLOW}")
    require(seen["event"] == "workflow_dispatch" and seen["head_repository"]["id"] == seen["repository"]["id"],
            f"run {run} was not started in this repository")
    require(seen["status"] == "completed" and seen["conclusion"] == "success", f"run {run} did not pass")
    title = re.fullmatch(f"long-checks {re.escape(suite)} ([0-9a-f]{{40}})(?: [0-9a-f]{{16}})?", seen["display_title"])
    require(title is not None, f"run {run} did not run {suite}")
    name = runpy.run_path(str(root / CHECKS))["artifact"](suite, 1)
    number, digest = uploaded(root, suite, run, name)
    return title[1], {"suite": suite, "run": run, "attempt": seen["run_attempt"], "workflow": WORKFLOW,
                      "workflowCommit": seen["head_sha"], "artifact": number, "sha256": digest}


def check_new(root, base):
    """Ask GitHub about each hosted run that the base does not have. A row alone is no run."""
    before = {}
    if git(root, "ls-tree", base, "--", RUNS):
        before = json.loads(git(root, "show", f"{base}:{RUNS}"))
    for step in STEPS:
        row = row_of(root, step)
        if row is None or before.get(step) == row:
            continue
        check_form(step, row)
        require(run_on_github(root, step, row["hosted"]["run"]) == (row["commit"], row["hosted"]),
                f"GitHub names another commit, attempt or artifact for the hosted run of {step}")


def take(root, step, run):
    """Fetch the artifact of a hosted run from GitHub, check it, and write it with its receipts."""
    require(step in STEPS, f"no hosted suite runs {step}. A hosted suite runs {', '.join(STEPS)}")
    commit, source = run_on_github(root, step, run)
    row = {"commit": commit, "hosted": source, "pins": ""}
    check_form(step, row)
    check_history(root, commit, source["workflowCommit"])
    for name in (commit, source["workflowCommit"]):
        require(git(root, "for-each-ref", "--contains", name, "refs/remotes/origin").strip(),
                f"{name} is on no branch of this repository")
    check_maker(root, step, commit)
    data = github(root, f"repos/{{owner}}/{{repo}}/actions/artifacts/{source['artifact']}/zip")
    changed = changed_since(root, step, row, data)
    require(not changed, f"these inputs changed after the run: {', '.join(changed[:5])}"
            + (f" and {len(changed) - 5} more" if len(changed) > 5 else ""))
    record, _ = check_record(root, step, row, data)
    with tempfile.TemporaryDirectory() as folder:
        live = Path(folder) / "live.json"
        live.write_text(json.dumps(record))
        subprocess.run([sys.executable, "-B", STEPS[step].checker, "write", str(live)], cwd=root, check=True)
    path = kept(root, step)
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_bytes(data)
    return row
