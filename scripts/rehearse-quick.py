"""Run the checks of a pull request on this computer, read from the workflow files themselves.

Without an option it runs the short commands, and a slow one when it reads a staged file. With
nothing staged, every file of the branch counts. It tests what the next commit would hold. `--full` runs
every step of every pull request job. Only that run can end with "SHORT CHECKS GREEN".
SLOW names the commands that took more than ten seconds on 29 December 2026.
"""
import argparse
import json
import os
import re
import shlex
import shutil
import subprocess
import sys
import tempfile
import time
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from typing import NamedTuple

from code_rules.withdrawn_rows import main_base

ROOT = Path(__file__).resolve().parents[1]
WORKFLOWS = ".github/workflows"
QUERY = "puts JSON.generate(ARGV.to_h { |f| [f, YAML.safe_load(File.read(f), aliases: true)] })"
CONDITIONS = {
    "github.event_name == 'pull_request'": True,
    "github.event_name == 'workflow_dispatch'": False,
    "github.ref == 'refs/heads/main' || github.event_name == 'pull_request'": True,
    "github.ref == 'refs/heads/main'": False,
    "${{ !cancelled() }}": True,
}
PREPARES = {"actions/checkout", "actions/setup-node", "leanprover/lean-action", "actions/upload-pages-artifact"}
UV = "uv tool run --offline --from uv==0.14.0 uv"
TOOLS = (
    ("uv 0.14.0", r"pipx install uv==0\.14\.0", f"{UV} --version | grep '^uv 0[.]14[.]0'"),
    ("Rust 1.100.0", r"rustup toolchain install 1\.100\.0 .*", "rustup run 1.100.0 rustc --version | grep '1[.]100[.]0 '"),
    ("Clippy", r"rustup component add clippy", "cargo clippy --version"),
    ("Pandoc 3.9.0.2", r"(?s)curl .*pandoc.*", "pandoc --version | grep -x 'pandoc 3.9.0.2'"),
)
SLOW = {
    "cargo clippy", "tests/test_scalar_review.py", "tests/test_sdk_host_conformance.py", "tests/test_lean_coupling.py",
    "tests/test_reader_pages.py", "tests/test_evidence_pins.py", "tests/test_evidence_overlap.py",
    "tests/test_replay_native_220.py", "tests/test_compact_capability_register.py", "tests/test_run_native_checks.py",
    "sdk/typescript/test/check-bundle-pins.py", "tests/test_code_rules.py", "tests/test_rehearse_quick.py", "tests/test_runtime_suites.py",
    "tests/test_internal_modules.py", "tests/test_evidence_refresh.py", "tests/test_localnet10_runtime.py",
    "tests/test_proof_source_closure.py", "tests/test_list_source_pin_consumers.py", "tests/test_replay_live_receipts.py",
}
WORKERS = 6


class Step(NamedTuple):
    job: str
    name: str
    text: str
    folder: str
    env: dict
    lacks: str = ""


class Command(NamedTuple):
    label: str
    step: Step
    text: str
    after: tuple = ()


def git(root, *args):
    clean = {key: value for key, value in os.environ.items()
             if not key.startswith("GIT_") or key == "GIT_INDEX_FILE" and args == ("write-tree",)}
    return subprocess.check_output(["git", *args], cwd=root, text=True, env=clean).strip()


def matches(name, pattern):
    form = re.escape(pattern).replace(r"\*\*/", "(?:.*/)?").replace(r"\*\*", ".*").replace(r"\*", "[^/]*")
    return re.fullmatch(form, name) is not None


def starts(events, changed):
    """Whether a pull request with these files starts a workflow."""
    if not isinstance(events, dict):
        return "pull_request" in ([events] if isinstance(events, str) else events)
    if "pull_request" not in events:
        return False
    rule = events["pull_request"] or {}
    if unknown := rule.keys() - {"paths", "paths-ignore"}:
        raise ValueError(f"cannot read the pull request filter {sorted(unknown)}")
    if "paths" in rule:
        return any(matches(name, form) for name in changed for form in rule["paths"])
    return not changed or any(not any(matches(name, form) for form in rule.get("paths-ignore", ())) for name in changed)


def holds(item, where):
    condition = item.get("if")
    if condition is not None and condition not in CONDITIONS:
        raise ValueError(f"{where}: cannot read the condition {condition!r}. Add it to CONDITIONS in {Path(__file__).name}")
    return condition is None or CONDITIONS[condition]


def read_step(raw, job, where):
    keys = {"name", "if", "run", "shell", "env", "working-directory", "uses", "with", "id"}
    if unknown := raw.keys() - keys:
        raise ValueError(f"{where}: cannot read {sorted(unknown)}")
    if "uses" in raw:
        action = raw["uses"].split("@")[0]
        return None if action in PREPARES else Step(job, raw.get("name", action), "", ".", {}, f"the action {action}")
    if raw.get("shell", "bash") != "bash":
        return Step(job, raw.get("name", where), "", ".", {}, f"the shell {raw['shell']}")
    return Step(job, raw.get("name") or raw["run"].splitlines()[0], raw["run"], raw.get("working-directory", "."),
                {key: str(value) for key, value in raw.get("env", {}).items()})


def pull_request_steps(root, changed):
    """Return every step that a pull request with these files runs, in the order of the workflow files."""
    files = sorted(str(path.relative_to(root)) for path in (root / WORKFLOWS).glob("*.yml"))
    documents = json.loads(subprocess.check_output(["ruby", "-ryaml", "-rjson", "-e", QUERY, *files], cwd=root))
    steps = []
    for file, document in documents.items():
        if not starts(document.get("on", document.get("true")), changed):
            continue
        for key, job in document["jobs"].items():
            where = f"{Path(file).name}:{key}"
            if unknown := job.keys() - {"name", "if", "needs", "runs-on", "timeout-minutes", "steps", "permissions",
                                        "environment"}:
                raise ValueError(f"{where}: cannot read {sorted(unknown)}")
            if holds(job, where):
                steps += [step for raw in job["steps"] if holds(raw, where) and (step := read_step(raw, where, where))]
    return steps


def adapted(step, folder):
    """Return the step for this computer without network, and the tools that it expects."""
    text, needs = step.text, []
    for tool, form, check in TOOLS:
        if re.search(form, text):
            text = re.sub(form, ":", text)
            needs.append((tool, check))
    text = text.replace("uv run --project", f"{UV} run --project")
    place = step.folder.replace("${{ runner.temp }}", str(folder))
    unknown = re.search(r"\$\{\{.*?\}\}", "\n".join([text, place, *step.env.values()]))
    return step._replace(text=text, folder=place, lacks=step.lacks or (f"the value {unknown[0]}" if unknown else "")), needs


def blocks(text):
    """Split a shell text into its top level commands. Bash decides where one ends."""
    waiting, found = [], []
    for line in text.splitlines():
        if not waiting and (not line.strip() or line.lstrip().startswith("#")):
            continue
        waiting.append(line)
        block = "\n".join(waiting)
        if not line.endswith("\\") and not subprocess.run(["bash", "-n", "-c", block], capture_output=True, check=False).returncode:
            found.append(block)
            waiting = []
    if waiting:
        raise ValueError(f"cannot split {waiting[0]!r}")
    return found


def commands(steps, root):
    """Return each command of the steps once. A list of test files becomes one command for each file.

    A command waits for each package installation before it in its job.
    """
    found, installed = {}, {}
    for step in steps:
        setup = ""
        for block in blocks(step.text):
            if "set --" in block:
                setup += block + "\n"
                continue
            line = " ".join(block.replace("\\\n", " ").split())
            listed = re.fullmatch(r"(.* (?:-m unittest|scripts/run-python-tests\.py)) ((?:tests|sdk)/.*)", line)
            files = subprocess.check_output(["bash", "-c", f"printf '%s\\n' {listed[2]}"], cwd=root,
                                            text=True).split() if listed else [None]
            for file in files:
                text = setup + (f"{listed[1]} {shlex.quote(file)}" if file else block)
                label = file or re.sub(r"(?:python3(?:\.12)?|ruby|bash|node) (?:-B )?(?:--test )?", "", line)
                found.setdefault(text, Command(label, step, text, installed.get(step.job, ())))
                if line.startswith("npm ci"):
                    installed[step.job] = (*installed.get(step.job, ()), text)
    return list(found.values())


def environment(folder):
    """Return an environment with the tools of the hosted computer and without network."""
    home = Path.home()
    cargo = Path(os.environ.get("CARGO_HOME", home / ".cargo"))
    search = os.pathsep.join([os.environ["PATH"], str(cargo / "bin"), str(home / ".elan/bin")])
    names = {"python3": "python3.12", "python3.12": "python3.12",
             **{name: name for name in ("bash", "uv", "node", "npm", "zsh", "lean", "lake", "pandoc")}}
    places = {name: shutil.which(program, path=search) for name, program in names.items()}
    tools = folder / "bin"
    tools.mkdir()
    for name, place in places.items():
        if place:
            (tools / name).symlink_to(Path(place).absolute())
    kept = {key: os.environ[key] for key in ("HOME", "TMPDIR", "LANG", "RUSTUP_HOME", "USER") if key in os.environ}
    missing = sorted({names[name] for name, place in places.items() if not place} - {"pandoc"})
    return dict(kept, CARGO_HOME=str(cargo), PATH=f"{tools}:{cargo}/bin:/usr/bin:/bin:/usr/sbin:/sbin",
                GITHUB_EVENT_NAME="pull_request", UV_OFFLINE="1", UV_LOCKED="true", UV_PYTHON="3.12",
                CARGO_NET_OFFLINE="true", npm_config_offline="true", RUSTUP_TOOLCHAIN="1.100.0",
                PYTHONDONTWRITEBYTECODE="1"), missing


def checkout(folder):
    """Copy what the next commit would hold and merge it on its base, as the hosted run does."""
    base, head, tree = main_base(ROOT), git(ROOT, "rev-parse", "HEAD"), git(ROOT, "write-tree")
    root = folder / "checkout"
    git(ROOT, "clone", "--quiet", "--shared", "--no-checkout", str(ROOT), str(root))
    git(root, "update-ref", "refs/remotes/origin/main", base)
    names = ("-c", "user.name=Rehearsal", "-c", "user.email=local@example.invalid")
    proposed = head if tree == git(root, "rev-parse", f"{head}^{{tree}}") else git(
        root, *names, "commit-tree", tree, "-p", head, "-m", "Staged changes")
    merge = git(root, *names, "commit-tree", tree, "-p", base, "-p", proposed, "-m", "Local quick rehearsal")
    git(root, "checkout", "--quiet", "--detach", merge)
    if git(root, "rev-parse", "HEAD^{tree}") != tree or git(root, "status", "--porcelain"):
        raise ValueError("the copy differs from the staged tree")
    return root, base, proposed == head and head


class Runner:
    """Run commands in the copy, keep a log of each and count the outcomes."""

    def __init__(self, folder, root, logs):
        self.folder, self.root, self.logs = folder, root, logs
        self.env, self.missing = environment(folder)
        self.tools = {}
        self.count = {"PASS": 0, "FAIL": 0, "NOT RUN": 0}

    def shell(self, text, folder=".", env=None, log=subprocess.DEVNULL):
        return subprocess.run(["bash", "-eo", "pipefail", "-c", text], cwd=self.root / folder,
                              env=self.env | (env or {}), stdout=log, stderr=subprocess.STDOUT, check=False).returncode

    def lacking(self, step):
        """Return the step for this computer, and what it lacks here."""
        step, needs = adapted(step, self.folder)
        for tool, check in needs:
            if tool not in self.tools:
                self.tools[tool] = not self.shell(check, step.folder if (self.root / step.folder).is_dir() else ".")
            if not self.tools[tool]:
                return step, tool
        return step, step.lacks or ", ".join(self.missing)

    def run(self, number, label, step):
        step, lacks = self.lacking(step)
        started, log = time.monotonic(), self.logs / f"quick-{number:03}.log"
        with log.open("w") as output:
            failed = None if lacks else self.shell(step.text, step.folder, step.env, output)
        state = "NOT RUN" if lacks else "FAIL" if failed else "PASS"
        return state, round(time.monotonic() - started, 1), label, lacks, log

    def report(self, outcome):
        state, seconds, label, lacks, log = outcome
        self.count[state] += 1
        print(state, f"{seconds}s", label, f"(needs {lacks})" if lacks else "", flush=True)
        if state == "FAIL":
            print(*(f"    {line}" for line in log.read_text(errors="replace").splitlines()[-12:]), f"    {log}", sep="\n")


def files_named(text, root):
    """Return the files that a text names by path, and the scripts that it imports."""
    words = {word for word in set(re.findall(r"[\w./-]*\w\.\w+", text)) if (root / word).is_file()}
    modules = set(re.findall(r"^\s*(?:import|from) (\w+)", text, re.MULTILINE))
    for names in re.findall(r"\bcode_rules(?:\.| import )(\w+(?:, \w+)*)", text):
        modules |= {f"code_rules/{name}" for name in names.split(", ")}
    return words | {f"scripts/{name}.py" for name in modules if (root / f"scripts/{name}.py").is_file()}


def reached(command, changed, root):
    """Whether the fast part runs a command. A slow one needs a changed file that it or its scripts name."""
    if not any(name in command.text for name in SLOW):
        return True
    known = files_named(command.text, root)
    for _ in range(2):
        known |= {name for file in known if file.endswith((".py", ".mjs", ".sh"))
                  for name in files_named((root / file).read_text(errors="replace"), root)}
    return bool(known & set(changed))


def dropped(before, after, root):
    """Return the commands that the base runs and this change does not, unless their file is gone."""
    kept = {command.text for command in after}
    return [command.label for command in before if command.text not in kept
            and all((root / word).exists() for word in re.findall(r"[\w./-]+\.(?:py|sh|mjs|ts|rb)\b", command.label))]


def base_commands(folder, root, base, changed):
    """Return the commands of the workflow files on the base."""
    copy = folder / "base"
    copy.mkdir()
    subprocess.run(f"git archive {base} {WORKFLOWS} | tar -x -C {shlex.quote(str(copy))}", shell=True, cwd=root, check=True)
    return commands(pull_request_steps(copy, changed), root)


def fast(runner, chosen, changed):
    """Run the short commands side by side, and the slow ones that the change reaches."""
    now = [command for command in chosen if reached(command, changed, runner.root)]
    jobs = {}

    def run(number, command):
        for text in command.after:
            jobs[text].result()
        return runner.run(number, command.label, command.step._replace(text=command.text))

    with ThreadPoolExecutor(WORKERS) as pool:
        for number, command in enumerate(now, 1):
            jobs[command.text] = pool.submit(run, number, command)
        for job in jobs.values():
            runner.report(job.result())
    later = [command.label for command in chosen if command not in now]
    print(f"LATER {len(later)} slow commands wait for --full:", *later, sep="\n    ")


def full(runner, steps):
    stopped = {}
    for number, step in enumerate(steps, 1):
        if step.job in stopped:
            step = step._replace(lacks=stopped[step.job])
        outcome = runner.run(number, f"{step.job} {step.name}", step)
        if outcome[0] == "NOT RUN":
            stopped.setdefault(step.job, outcome[3])
        runner.report(outcome)


def rehearse(args):
    started = time.monotonic()
    if sys.platform == "darwin":
        print("A run on macOS does not cover the Linux tool versions.")
    logs = args.logs.resolve()
    logs.mkdir(parents=True, exist_ok=True)
    (ROOT / "build/experiments").mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=ROOT / "build/experiments") as directory:
        folder = Path(directory)
        root, base, commit = checkout(folder)
        changed = git(root, "diff", "--name-only", "HEAD^1", "HEAD").splitlines()
        steps = pull_request_steps(root, changed)
        chosen = commands(steps, root)
        gone = [name for name in dropped(base_commands(folder, root, base, changed), chosen, root)
                if name not in args.dropped]
        runner = Runner(folder, root, logs)
        if args.full:
            full(runner, steps)
        else:
            fast(runner, chosen, changed if commit else git(root, "diff", "--name-only", "HEAD^2^", "HEAD").splitlines())
    for name in gone:
        print(f"DROPPED {name}. No pull request job runs it any more. If this is right: "
              f"--full --dropped {shlex.quote(name)}")
    print(", ".join(f"{number} {state}" for state, number in runner.count.items()),
          f"in {time.monotonic() - started:.0f}s, base {base[:9]}, {len(changed)} changed files, logs in {logs}")
    lost = gone and args.full
    if lost or runner.count["FAIL"] or runner.count["NOT RUN"] or not runner.count["PASS"]:
        print("SHORT CHECKS NOT GREEN")
        return 1 if lost or runner.count["FAIL"] else 2
    if args.full:
        print(f"SHORT CHECKS GREEN {commit or 'for staged changes, no commit yet'}")
    else:
        print("The fast part passed. This is not a READY: run --full.")
    return 0


def main(arguments):
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--full", action="store_true", help="run every step of every pull request job")
    parser.add_argument("--linux", action="store_true", help="run them all in Ubuntu with Docker")
    parser.add_argument("--dropped", action="append", default=[], metavar="COMMAND",
                        help="accept that no pull request job runs this command any more")
    parser.add_argument("logs", type=Path, nargs="?", default=ROOT / "build/rehearsal")
    args = parser.parse_args(arguments)
    if args.linux:
        return subprocess.call(["bash", ROOT / "scripts/rehearse-quick-linux.sh", args.logs.resolve()])
    return rehearse(args)


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
