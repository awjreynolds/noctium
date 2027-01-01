"""Read the Python and Node commands of the jobs `quick*` from ci.yml.

ci.yml is the one place where a step lives. LEFT_OUT names the files that stay out, NEEDS the tools
without which a file stays out, PART the test class that runs without that tool, and PICKED the quick
tests of a file that no quick job runs.
"""
import glob
from pathlib import Path
import re
import shutil

WORKFLOW = ".github/workflows/ci.yml"
LISTS = r"(python3 -B|uv run .* python -B) (-m unittest|scripts/run-python-tests\.py) (.*)"
CONTROL = re.compile(r"#.*|fi|else|done|esac|if .*; then|for \w+ in .*(; do)?|while .*; do|case .* in|set -- .*"
                     r'|\[ "\$GITHUB_EVENT_NAME" .*')
WHITESPACE = "git diff --check HEAD^1 HEAD"
RUNNER = "scripts/run-python-tests.py"
SLOW = "takes more than 30 seconds"
PACKAGES = "sdk/typescript/node_modules"
NPM = "needs the npm packages of "
BASED = "runs only with --base"
LEFT_OUT = {
    "scripts/job_time.py": "measures a job on GitHub",
    "scripts/run-other-tests.py": "takes some minutes",
    "tests/test_rehearse_quick.py": SLOW,
    "tests/test_compiler_identity.py": "takes more than a minute",
    "tests/test_scalar_review.py": SLOW,
    "tests/test_lean_coupling.py": SLOW,
    "tests/test_sdk_host_conformance.py": SLOW,
    "tests/test_evidence_overlap.py": SLOW,
    "tests/test_check_either_key.py": SLOW,
    "sdk/typescript/test/check-bundle-pins.py": NPM + "sdk/typescript",
    "tests/test_host_recovery_record.py": NPM + "sdk/typescript",
    "tests/check-unbound-names.test.mjs": NPM + "sdk/typescript",
    "scripts/check-unbound-names.mjs": NPM + "sdk/typescript",
    "scripts/preview/funding.test.mjs": NPM + "scripts/preview",
}
NEEDS = {
    "scripts/check-code-rules.py": "cargo",
    "sdk/typescript/test/check-bundle-pins.py": "node",
    "tests/test_host_recovery_record.py": "node",
    "tests/test_unrun_lean.py": "lean",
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
    "tests/test_rehearse_quick.py": "lake lean node npm python3.12 ruby",
    "tests/test_run_compact_comparisons.py": "node",
    "tests/test_runtime_suites.py": "cargo",
}
PART = {"tests/test_replay_native_220.py": "CommittedArtifacts"}
PICKED = {
    "tests/test_unrun_lean.py": (
        "UnrunLeanTests.test_all_selects_named_files_but_not_prepared_ones",
        "UnrunLeanTests.test_every_lean_file_of_this_repository_is_compiled",
    ),
}


def job_lines(text):
    """Return the shell lines of the jobs whose key starts with quick, continued lines joined."""
    jobs = re.split(r"^  (?=[\w-]+:\n)", text.partition("\njobs:\n")[2], flags=re.M)
    chosen = [job for job in jobs if re.match(r"quick[\w-]*:\n", job)]
    if not chosen:
        raise ValueError(f"{WORKFLOW} has no job whose key starts with quick")
    found, inside = [], None
    for line in "\n".join(chosen).replace("\\\n", " ").splitlines():
        depth = len(line) - len(line.lstrip())
        if inside is not None and (depth > inside or not line.strip()):
            found.append(line)
            continue
        inside = None
        if step := re.match(r"( *(?:- )?)run: (.*)", line):
            inside = len(step[1]) if step[2] in ("|", "|-", ">", ">-") else None
            found += [] if inside is not None else [step[2].strip("'")]
    return [" ".join(line.split()) for line in found if line.strip()]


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
    """Return the picked tests and the commands of the jobs, and every other shell line of the jobs."""
    found, other = [(file, *tests) for file, tests in PICKED.items()], []
    for line in job_lines((root / WORKFLOW).read_text()):
        given = re.sub(r"^python3 (?!-B )", "python3 -B ", line).replace('"$@"', f"--base {base}" if base else "")
        listed = re.fullmatch(LISTS, given)
        if listed and "$" not in given:
            start = (*listed[1].split(), "-m", "unittest") if listed[1].startswith("uv ") else (RUNNER,)
            found += [(*start, name) for word in listed[3].split() for name in expanded(word, root)]
        elif re.match(r"python3 -B \S+\.py\b|uv run .*\.py\b", given) and "$" not in given:
            words = tuple(given.split())
            command = words if words[0] == "uv" else words[2:]
            expanded(file_of(command), root)
            found.append(command)
        elif re.match(r"node (--test )?[^-\s]", line) and "$" not in line:
            start = 2 if line.startswith("node --test ") else 1
            words = line.split()
            found.append((*words[:start], *(name for word in words[start:] for name in expanded(word, root))))
        elif line != WHITESPACE and not CONTROL.fullmatch(line):
            other.append(line)
    return list(dict.fromkeys(found)), list(dict.fromkeys(other))


def file_of(command):
    """Return the file that a command runs."""
    return next(word for word in command if word.endswith((".py", ".mjs", ".ts")) and word != RUNNER)


def choose(command, base=None, packages=False):
    """Return the command to run here, or None, and what stays out with the reason."""
    file = file_of(command)
    shown = " ".join(command) if command[0] == "node" else file
    why = LEFT_OUT.get(file)
    if why and not (base and (why == SLOW or packages and why.startswith(NPM))):
        return None, f"{shown}: {why}"
    if command[0] == "node" and not base:
        return None, f"{shown}: {BASED}"
    needed = [tool for tool in (command[0] if command[0] in ("uv", "node") else None, *NEEDS.get(file, "").split()) if tool]
    tool = next((tool for tool in needed if shutil.which(tool) is None), None)
    if tool is None:
        return command, None
    if part := PART.get(file):
        return (file, part), f"{file} without {part}: needs {tool}"
    return None, f"{shown}: needs {tool}"


def absent_tool(output):
    """Return the program of NEEDS that a failed command did not find on this computer, or None."""
    for tool in sorted({tool for tools in NEEDS.values() for tool in tools.split()}):
        if shutil.which(tool) is None and re.search(
                rf"No such file or directory: '{tool}'|\b{tool}: (?:command )?not found", output):
            return tool
    return None


def stale(commands):
    """Return the entries that name no command of the jobs, and parts without a tool."""
    files = {file_of(command) for command in commands}
    return sorted(({*LEFT_OUT, *NEEDS} - files) | (PART.keys() - NEEDS.keys()))
