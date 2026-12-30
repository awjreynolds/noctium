"""Run the checks of a pull request on this computer, read from the workflow files themselves.

Without an option it runs the short commands, and a slow one when it reads a staged file. With
nothing staged, every file of the branch counts. It tests what the next commit would hold. `--full` runs
every step of every pull request job. Only that run can end with "SHORT CHECKS GREEN".
When a Lean file changed, it also compares the published theorems. On GitHub only a person can start that.
SLOW names the commands that took more than ten seconds on 29 December 2026.
What pull_request_steps.py cannot read is NOT RUN, and then nothing else runs either.
"""
import argparse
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

from code_rules.withdrawn_rows import main_base
from pull_request_steps import HOSTED_ONLY, PROBES, SHELLS, WORKFLOWS, Step, commands, dropped, read

ROOT = Path(__file__).resolve().parents[1]
SLOW = {
    "cargo clippy", "cargo +1.100.0 check --locked --workspace --all-features --all-targets",
    "tests/test_scalar_review.py", "tests/test_sdk_host_conformance.py", "tests/test_lean_coupling.py",
    "scripts/required-checks.py links", "tests/test_evidence_pins.py", "tests/test_evidence_overlap.py",
    "tests/test_replay_native_220.py", "tests/test_compact_capability_register.py", "tests/test_run_native_checks.py",
    "sdk/typescript/test/check-bundle-pins.py", "tests/test_code_rules.py", "tests/test_rehearse_quick.py", "tests/test_runtime_suites.py",
    "tests/test_internal_modules.py", "tests/test_evidence_refresh.py", "tests/test_localnet10_runtime.py",
    "tests/test_proof_source_closure.py", "tests/test_list_source_pin_consumers.py", "tests/test_replay_live_receipts.py",
}
THEOREMS = Step("local", "Compare the published theorems", ("python3 -B scripts/proofs/published-statements.py",),
                ".", SHELLS["bash"], {}, ())
WORKERS = 6
DEAD_PROXY = dict.fromkeys(("http_proxy", "https_proxy", "all_proxy", "HTTPS_PROXY", "ALL_PROXY"), "http://127.0.0.1:9")


def git(root, *args):
    clean = {key: value for key, value in os.environ.items()
             if not key.startswith("GIT_") or key == "GIT_INDEX_FILE" and args == ("write-tree",)}
    return subprocess.check_output(["git", *args], cwd=root, text=True, env=clean).strip()


def environment(folder):
    """Return an environment with the tools of the hosted computer and without network."""
    home = Path.home()
    cargo = Path(os.environ.get("CARGO_HOME", home / ".cargo"))
    search = os.pathsep.join([os.environ["PATH"], str(cargo / "bin"), str(home / ".elan/bin")])
    names = {"python3": "python3.12", "python3.12": "python3.12",
             **{name: name for name in ("bash", "node", "npm", "zsh", "lean", "lake", "pandoc")}}
    places = {name: shutil.which(program, path=search) for name, program in names.items()}
    tools = folder / "bin"
    tools.mkdir()
    for name, place in places.items():
        if place:
            (tools / name).symlink_to(Path(place).absolute())
    if uv := shutil.which("uv", path=search):
        (tools / "uv").write_text(f'#!/bin/bash\nexec {shlex.quote(uv)} tool run --offline --from uv==0.14.0 uv "$@"\n')
        (tools / "uv").chmod(0o755)
    kept = {key: os.environ[key] for key in ("HOME", "TMPDIR", "LANG", "LEAN_NUM_THREADS", "RUSTUP_HOME", "USER") if key in os.environ}
    missing = sorted({names[name] for name, place in places.items() if not place} - {"pandoc", "zsh"})
    return dict(kept, **DEAD_PROXY, no_proxy="localhost,127.0.0.1,::1", CARGO_HOME=str(cargo), PATH=f"{tools}:{cargo}/bin:/usr/bin:/bin:/usr/sbin:/sbin",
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
        self.root, self.logs = root, logs
        self.env, self.missing = environment(folder)
        self.tools, self.started = {}, time.monotonic()
        self.count = {"PASS": 0, "FAIL": 0, "NOT RUN": 0}

    def shell(self, text, step, log=subprocess.DEVNULL):
        return subprocess.run(["bash", *step.shell, "-c", text], cwd=self.root / step.folder,
                              env=self.env | step.env, stdout=log, stderr=subprocess.STDOUT, check=False).returncode

    def lacking(self, step):
        """Return the first tool that a step expects and this computer does not have."""
        for tool in step.needs:
            if tool not in self.tools:
                self.tools[tool] = not self.shell(PROBES[tool], step)
            if not self.tools[tool]:
                return tool
        return ", ".join(self.missing)

    def run(self, number, label, step, text):
        lacks = self.lacking(step)
        started, log = time.monotonic(), self.logs / f"quick-{number:03}.log"
        with log.open("w") as output:
            failed = None if lacks else self.shell(text, step, output)
        state = "NOT RUN" if lacks else "FAIL" if failed else "PASS"
        return state, round(time.monotonic() - started, 1), label, lacks, log

    def report(self, outcome):
        state, seconds, label, lacks, log = outcome
        self.count[state] += 1
        print(state, f"{seconds}s", label, f"(needs {lacks})" if lacks else "", flush=True)
        if state == "FAIL":
            print(*(f"    {line}" for line in log.read_text(errors="replace").splitlines()[-12:]), f"    {log}", sep="\n")


def files_named(text, root, changed):
    """Return the files that a text names by path, and the scripts that it imports, also a deleted one."""
    words = set(re.findall(r"[\w./-]*\w\.\w+", text))
    modules = set(re.findall(r"^\s*(?:import|from) (\w+)", text, re.MULTILINE))
    for names in re.findall(r"\bcode_rules(?:\.| import )(\w+(?:, \w+)*)", text):
        modules |= {f"code_rules/{name}" for name in names.split(", ")}
    words |= {f"scripts/{name}.py" for name in modules}
    return {word for word in words if word in changed or (root / word).is_file()}


def reached(command, changed, root):
    """Whether the fast part runs a command. A slow one needs a changed file that it or its scripts name."""
    return not any(name in command.text for name in SLOW) or names_changed(command.text, changed, root)


def names_changed(text, changed, root):
    """Whether a command or the scripts behind it name a changed file."""
    known = files_named(text, root, changed)
    for _ in range(2):
        known |= {name for file in known if file.endswith((".py", ".mjs", ".sh")) and (root / file).is_file()
                  for name in files_named((root / file).read_text(errors="replace"), root, changed)}
    return bool(known & set(changed))


def base_reading(folder, root, base):
    """Read the workflow files of the base."""
    copy = folder / "base"
    copy.mkdir()
    subprocess.run(f"git archive {base} {WORKFLOWS} | tar -x -C {shlex.quote(str(copy))}", shell=True, cwd=root, check=True)
    return read(copy, [])


def fast(runner, chosen, changed):
    """Run the short commands side by side, and the slow ones that the change reaches."""
    now = [command for command in chosen if reached(command, changed, runner.root)]
    jobs = {}

    def run(number, command):
        for key in command.after:
            jobs[key].result()
        return runner.run(number, command.label, command.step, command.text)

    with ThreadPoolExecutor(WORKERS) as pool:
        for number, command in enumerate(now, 1):
            jobs[command.key] = pool.submit(run, number, command)
        for job in jobs.values():
            runner.report(job.result())
    later = [command.label for command in chosen if command not in now]
    print(f"LATER {len(later)} slow commands wait for --full:", *later, sep="\n    ")


def full(runner, steps):
    for number, step in enumerate(steps, 1):
        runner.report(runner.run(number, f"{step.job} {step.name}", step, "\n".join(step.blocks)))


def theorems_reached(changed, root):
    """Whether a change can reach the published theorems, their list or its check."""
    return any(name.endswith(".lean") or name in {"lean-toolchain", "lake-manifest.json"} for name in changed) or (
        names_changed(THEOREMS.blocks[0], changed, root))


def compare_theorems(runner, number):
    """Compare the theorems in the copy. The compiled library is copied, and Lake compiles what differs."""
    built, copy = ROOT / ".lake/build", runner.root / ".lake/build"
    if built.is_dir() and not copy.exists():
        copy.parent.mkdir(exist_ok=True)
        clone = ["-c"] if sys.platform == "darwin" else []
        subprocess.run(["cp", *clone, "-R", built, copy], check=True)
    runner.report(runner.run(number, f"{THEOREMS.job} {THEOREMS.name}", THEOREMS, THEOREMS.blocks[0]))


def changed_files(root, *revisions):
    """Return the changed files. A renamed file counts with its old and its new path."""
    return [name for name in git(root, "diff", "--no-renames", "--name-only", "-z", *revisions).split("\0") if name]


def verdict(runner, lost, changed, commit, full_run):
    """Print the last lines and return the exit code: 0 passed, 1 failed or dropped, 2 not run."""
    for name in lost:
        print(f"DROPPED {name}. No pull request job runs it any more. If this is right: --dropped {shlex.quote(name)}, "
              "or a line of NOCTIUM_DROPPED for the commit hook")
    print("HOSTED ONLY", ", ".join(HOSTED_ONLY), "and the actions themselves")
    print(", ".join(f"{number} {state}" for state, number in runner.count.items()),
          f"in {time.monotonic() - runner.started:.0f}s, {len(changed)} changed files, logs in {runner.logs}")
    if lost or runner.count["FAIL"] or runner.count["NOT RUN"] or not runner.count["PASS"]:
        print("SHORT CHECKS NOT GREEN")
        return 1 if lost or runner.count["FAIL"] else 2
    print(f"SHORT CHECKS GREEN {commit or 'for staged changes, no commit yet'}" if full_run else
          "The fast part passed. This is not a READY: run --full.")
    return 0


def rehearse(args):
    if sys.platform == "darwin":
        print("A run on macOS does not cover the Linux tool versions.")
    logs = args.logs.resolve()
    logs.mkdir(parents=True, exist_ok=True)
    (ROOT / "build/experiments").mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=ROOT / "build/experiments") as directory:
        folder = Path(directory)
        root, base, commit = checkout(folder)
        changed = changed_files(root, "HEAD^1", "HEAD")
        reading = read(root, changed)
        if reading.unknown:
            print(*(f"NOT RUN {what}. scripts/pull_request_steps.py does not know it." for what in reading.unknown), sep="\n")
            print("SHORT CHECKS NOT GREEN")
            return 2
        accepted = {*args.dropped, *os.environ.get("NOCTIUM_DROPPED", "").splitlines()}
        lost = [name for name in dropped(base_reading(folder, root, base), reading, root) if name not in accepted]
        runner = Runner(folder, root, logs)
        theorems = theorems_reached(changed, root)
        if args.full:
            full(runner, reading.steps)
            if theorems:
                compare_theorems(runner, len(reading.steps) + 1)
        else:
            if theorems:
                print(f"LATER {THEOREMS.name} waits for --full")
            fast(runner, commands(reading.steps, root), changed if commit else changed_files(root, "HEAD^2^", "HEAD"))
    return verdict(runner, lost, changed, commit, args.full)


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
