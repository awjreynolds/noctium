"""Run ast-grep, Ruff and ShellCheck, and read the project's own checks."""

from __future__ import annotations

from collections.abc import Iterator
from concurrent.futures import ThreadPoolExecutor
import json
import os
from pathlib import Path
import re
import subprocess
import sys

from code_rules.hits import TEST_PATH, Hit, comment_hits, excuses, valid_statement
from code_rules.lean import lean_hits
from code_rules.paused_workflow_gaps import load as load_paused_gaps
from code_rules.sources import PARSED, ToolError, generated_binding

HERE = Path(__file__).resolve().parent
RUFF_RULES = {
    "BLE001": "swallowed-error",
    "E722": "swallowed-error",
    "F811": "lost-name",
    "F821": "lost-name",
}
MODULES = ("module-rust", "include-rust")
TEST_MODULES = ("test-module-rust", "test-include-rust")
PRODUCTION_RUST = ("runtime/src/", "runtime/web/src/")
UNIT_TEST = re.compile(
    r"(?:^|/)test[_-][^/]*$|_tests?\.\w+$|\.test\.\w+$|^tests/|/tests?/(?:common/|check-[^/]*\.py$)"
)
WORKERS = os.cpu_count() or 1
COMPARISONS = "tests/compact/"
UNRUN_FILE = re.compile(r"^  (\S+)$", re.MULTILINE)
UNRUN_TEST = re.compile(r"^(\S+):(\d+): (.+)$", re.MULTILINE)
VERSION_PROBLEM = re.compile(r"^([^:\s]+): (.+)$", re.MULTILINE)
ANYTHING = re.compile(r"\S")
SCANNED = re.compile(r"^sg: entity\|file\|(.+): language=\w+,appliedRuleCount=[1-9]", re.M)


def finished(
    command: list[str],
    root: Path,
    accepted: tuple[int, ...] = (0, 1),
    finding: re.Pattern[str] = ANYTHING,
) -> subprocess.CompletedProcess[str]:
    """Run a tool. Another exit code, or exit code 1 without a finding, stops the check."""
    done = subprocess.run(command, cwd=root, capture_output=True, text=True, check=False)
    crashed = done.returncode == 1 and not finding.search(done.stdout)
    if crashed or done.returncode not in accepted or done.stderr.startswith("ERROR"):
        raise ToolError(f"{' '.join(command[:4])} failed:\n{done.stderr or done.stdout}")
    return done


def output(command: list[str], root: Path, accepted: tuple[int, ...] = (0, 1)) -> str:
    """Run a tool and return what it printed."""
    return finished(command, root, accepted).stdout


def ast_grep(root: Path, files: list[str]) -> list[dict]:
    """Return the ast-grep matches of every rule file."""
    command = ["ast-grep", "scan", "--config", str(HERE / "sgconfig.yml")]
    command += ["--off=unused-suppression", "--json=stream", "--inspect=entity"]
    done = finished([*command, *files], root)
    if unread := sorted(set(files) - set(SCANNED.findall(done.stderr))):
        raise ToolError("ast-grep did not read:\n" + "\n".join(unread))
    return [json.loads(line) for line in done.stdout.splitlines()]


def module_paths(match: dict) -> list[str]:
    """Return the files that a Rust `mod name;` or `include!("path")` can mean."""
    source = Path(match["file"])
    names = match["metaVariables"]["single"]
    if "PATH" in names:
        return [str(source.parent / names["PATH"]["text"])]
    root = source.name in ("lib.rs", "main.rs", "mod.rs")
    folder = source.parent if root else source.with_suffix("")
    name = names["NAME"]["text"]
    return [str(folder / f"{name}.rs"), str(folder / name / "mod.rs")]


def rust_test_files(matches: list[dict]) -> set[str]:
    """Return the Rust files that only a test build compiles."""
    children: dict[str, set[str]] = {}
    pending = []
    for match in matches:
        if match["ruleId"] in MODULES:
            children.setdefault(match["file"], set()).update(module_paths(match))
        elif match["ruleId"] in TEST_MODULES:
            pending += module_paths(match)
    found: set[str] = set()
    while pending:
        path = pending.pop()
        if path not in found:
            found.add(path)
            pending += children.get(path, ())
    return found


def exempt(rule: str, path: str, tests: set[str]) -> bool:
    """Tell whether a rule about shipped code or evidence does not reach this file."""
    if rule == "panic":
        shipped = path.startswith(PRODUCTION_RUST)
        return not shipped or path in tests or bool(TEST_PATH.search(path))
    if rule == "comparison-evidence":
        return not path.startswith(COMPARISONS)
    return rule == "stand-in" and bool(UNIT_TEST.search(path))


def match_hits(match: dict, tests: set[str]) -> Iterator[Hit]:
    """Turn one ast-grep match into hits. The rule name ends with its language."""
    rule, _, language = match["ruleId"].rpartition("-")
    path, text = match["file"], match["text"]
    line = match["range"]["start"]["line"] + 1
    if rule == "comment":
        yield from comment_hits(language, path, line, text)
    elif rule == "embedded-lean":
        yield from lean_hits(path, text, line)
    elif rule == "comparison-command":
        yield Hit("comparison-evidence", path, line, text)
    elif rule not in ("docstring", "reason") and not exempt(rule, path, tests):
        yield Hit("comment" if rule == "text" else rule, path, line, text)
    if rule in ("docstring", "reason", "skipped-test"):
        yield from excuses(path, line, text)


def syntax_hits(root: Path, files: list[str]) -> Iterator[Hit]:
    """Report what the ast-grep rules find."""
    parsed = [name for name in files if name.endswith(PARSED)]
    matches = ast_grep(root, parsed) if parsed else []
    tests = rust_test_files(matches)
    documents = {}
    private = {(m["file"], m["range"]["start"]["line"]) for m in matches
               if m["ruleId"] == "private-doc-rust"}
    for match in matches:
        if match["ruleId"] == "module-rust" and "PATH" in match["metaVariables"]["single"]:
            target, = module_paths(match)
            try:
                generated = generated_binding(root / target)
            except OSError as error:
                raise ToolError(f"cannot read Rust module {target}: {error}") from error
            if generated:
                yield Hit("formatted-output", match["file"], match["range"]["start"]["line"] + 1, target)
        elif match["ruleId"] in ("private-doc-rust", "function-doc-rust"):
            path, index = match["file"], match["range"]["start"]["line"]
            if path not in documents:
                documents[path] = (root / path).read_text().splitlines()
            if valid_statement(documents[path], index + 1, False):
                continue
            if match["ruleId"] == "function-doc-rust" and (path, index) in private:
                continue
            yield from match_hits(match, tests)
        elif match["ruleId"] not in (*MODULES, *TEST_MODULES):
            yield from match_hits(match, tests)


def ruff_hits(root: Path, files: list[str]) -> Iterator[Hit]:
    """Report the Python errors that Ruff finds with our short rule list."""
    command = ["ruff", "check", "--no-cache", "--config", str(HERE / "ruff.toml")]
    command += ["--output-format=json", *files]
    for row in json.loads(output(command, root)) if files else ():
        path = str(Path(row["filename"]).relative_to(root))
        rule = RUFF_RULES.get(row["code"], "lost-name")
        yield Hit(rule, path, row["location"]["row"], f"{row['code']} {row['message']}")


def shell_hits(root: Path, files: list[str]) -> Iterator[Hit]:
    """Report the warnings and errors of ShellCheck."""
    command = ["shellcheck", "--norc", "--external-sources", "--severity=warning"]
    command.append("--format=json1")
    with ThreadPoolExecutor(WORKERS) as pool:
        reports = pool.map(lambda name: output([*command, name], root), files)
        rows = [row for text in reports for row in json.loads(text)["comments"]]
    for row in rows:
        yield Hit("shell-warning", row["file"], row["line"], f"SC{row['code']} {row['message']}")


def project_hits(root: Path) -> Iterator[Hit]:
    """Report unpublished versions, and the test files and Rust tests that no workflow runs."""
    scripts = root / "scripts"
    check = [sys.executable, "-B", str(scripts / "check-midnight-versions.py")]
    versions = finished(check, root, finding=VERSION_PROBLEM)
    for path, problem in VERSION_PROBLEM.findall(versions.stdout):
        yield Hit("unpublished-version", path, 1, problem)
    unrun = output([sys.executable, "-B", str(scripts / "list-unrun-tests.py")], root, (0,))
    paused = load_paused_gaps(root)
    paused_files = set(paused["files"])
    paused_tests = {(row["path"], f"{row['suite']} {row['name']}")
                    for row in paused["rustTests"]}
    for path in UNRUN_FILE.findall(unrun):
        if path not in paused_files:
            yield Hit("unrun-test-file", path, 1, "no workflow step reaches this test file")
    suites = [sys.executable, "-B", str(scripts / "check-runtime-suites.py"), "--unrun"]
    for path, line, test in UNRUN_TEST.findall(output(suites, root, (0,))):
        if (path, test) not in paused_tests:
            yield Hit("unrun-test", path, int(line), test)
