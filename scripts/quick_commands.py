"""Read the Python commands of the jobs `quick*` from ci.yml, for a computer with Git and Python only.

ci.yml is the one place where a step lives. LEFT_OUT names the files that stay out, NEEDS the tool
without which a file stays out, and PART the test class that runs without that tool.
"""
import glob
from pathlib import Path
import re
import shutil

WORKFLOW = ".github/workflows/ci.yml"
LISTS = r"python3 -B (?:-m unittest|scripts/run-python-tests\.py) (.*)"
OTHER = ("uv ", "node ", "npm ", "cargo ", "ruby ", "rustup ", "pipx ", "tests/", "bash ", "git ")
RUNNER = "scripts/run-python-tests.py"
SLOW = "takes more than 30 seconds"
LEFT_OUT = {
    "scripts/job_time.py": "measures a job on GitHub",
    "tests/test_scalar_review.py": SLOW,
    "tests/test_sdk_host_conformance.py": SLOW,
    "tests/test_evidence_overlap.py": SLOW,
    "tests/test_check_either_key.py": SLOW,
    "sdk/typescript/test/check-bundle-pins.py": "needs the npm packages of sdk/typescript",
    "tests/test_host_recovery_record.py": "needs the npm packages of sdk/typescript",
}
NEEDS = {
    "tests/test_cargo_target.py": "cargo",
    "tests/test_zkir_bootstrap_cache.py": "node",
    "tests/test_native_tool.py": "node",
    "tests/test_proving_parameters.py": "node",
    "tests/test_paused_hosts.py": "ruby",
    "tests/test_quick_jobs.py": "ruby",
    "tests/test_replay_native_220.py": "cc",
    "tests/test_evidence_refresh.py": "ruby",
    "tests/test_replay_live_receipts.py": "rustc",
    "tests/test_browser_indexer_state.py": "node",
    "scripts/check-runtime-suites.py": "cargo",
    "sdk/typescript/test/test_inspect_bridge.py": "node",
    "tests/test_core_sources.py": "lean",
    "tests/test_impact.py": "lean",
    "tests/test_localnet10_images.py": "node",
    "tests/test_localnet10_runtime.py": "node",
    "tests/test_partial_observer.py": "node",
    "tests/test_proof_source_closure.py": "lean",
    "tests/test_run_c_programs.py": "cc",
    "tests/test_run_compact_comparisons.py": "node",
    "tests/test_runtime_suites.py": "cargo",
}
PART = {"tests/test_replay_native_220.py": "CommittedArtifacts"}


def job_lines(text):
    """Return the shell lines of the jobs whose key starts with quick, continued lines joined."""
    jobs = re.split(r"^  (?=[\w-]+:\n)", text.partition("\njobs:\n")[2], flags=re.M)
    chosen = [job for job in jobs if re.match(r"quick[\w-]*:\n", job)]
    if not chosen:
        raise ValueError(f"{WORKFLOW} has no job whose key starts with quick")
    joined = "\n".join(chosen).replace("\\\n", " ")
    lines = [line.strip().removeprefix("- ").removeprefix("run: ") for line in joined.splitlines()]
    return [" ".join(line.split()) for line in lines]


def expanded(word, root):
    """Return the files of a word with {a,b} lists and `*`, as the shell does."""
    if brace := re.search(r"\{([^{}]*,[^{}]*)\}", word):
        parts = [word[:brace.start()] + part + word[brace.end():] for part in brace[1].split(",")]
        return [name for part in parts for name in expanded(part, root)]
    names = sorted(glob.glob(word, root_dir=root)) if "*" in word else [word]
    if missing := [name for name in names if not (root / name).is_file()] or ([word] if not names else []):
        raise ValueError(f"{WORKFLOW} names a file that is not here: {', '.join(missing)}")
    return names


def read(root, base):
    """Return the Python commands, one for each test file, and the other commands of the jobs."""
    found, other = [], []
    for line in job_lines((root / WORKFLOW).read_text()):
        if line.startswith("python3 ") and "$file" not in line:
            line = line if line.startswith("python3 -B ") else line.replace("python3 ", "python3 -B ", 1)
            if listed := re.fullmatch(LISTS, line):
                found += [(RUNNER, name)
                          for word in listed[1].split() for name in expanded(word, root)]
            else:
                words = line.replace('"$@"', f"--base {base}" if base else "").split()[2:]
                expanded(words[0], root)
                found.append(tuple(words))
        elif line == "git diff --check HEAD^1 HEAD":
            continue
        elif line.startswith(OTHER) or line.startswith("python3 "):
            other.append(line)
    return list(dict.fromkeys(found)), list(dict.fromkeys(other))


def file_of(command):
    return command[1] if command[0] == RUNNER else command[0]


def choose(command):
    """Return the command to run here, or None, and what stays out with the reason."""
    file = file_of(command)
    if why := LEFT_OUT.get(file):
        return None, f"{file}: {why}"
    tool = NEEDS.get(file)
    if tool is None or shutil.which(tool):
        return command, None
    if part := PART.get(file):
        return (file, part), f"{file} without {part}: needs {tool}"
    return None, f"{file}: needs {tool}"


def absent_tool(output):
    """Return the program of NEEDS that a failed command did not find on this computer, or None."""
    for tool in sorted(set(NEEDS.values())):
        if shutil.which(tool) is None and re.search(
                rf"No such file or directory: '{tool}'|\b{tool}: (?:command )?not found", output):
            return tool
    return None


def stale(commands):
    """Return the entries that name no command of the jobs, and parts without a tool."""
    files = {file_of(command) for command in commands}
    return sorted(({*LEFT_OUT, *NEEDS} - files) | (PART.keys() - NEEDS.keys()))
