"""List the tests that a join of two branches lost, from Git alone."""
import ast
from collections import Counter
from fnmatch import translate
from functools import lru_cache
from pathlib import Path
import re
import runpy
import subprocess
import tempfile

import rust_test_inventory

ROOT = Path(__file__).resolve().parents[1]
PLACE = re.compile(r"(?:^|/)(?:tests?/|test_[^/]*\.py$)|\.test\.")
SHELL = re.compile(r"(?:^|/)tests?/.*\.sh$|test[^/]*\.sh$")
TITLE = re.compile(r"""(?:(?<![\w.$"'`])(?:t\.)?(?:test|it)|\brequire\(\s*["']node:test["']\s*\))(?:\.\w+)?\s*\(\s*"""
                   r"""((?:"(?:\\.|[^"\\\n])*"|'(?:\\.|[^'\\\n])*'|`(?:\\.|[^`\\])*`|[^,"'`()])+?)\s*,""")
RUST = re.compile(r"\bmod\s+(?P<module>\w+)\s*\{|(?P<bracket>[{}])|#\[(?:\w+::)*test\b[^\]]*\](?:\s*#\[[^\]]*\])*\s*(?:pub(?:\([^)]*\))?\s+)?(?:async\s+)?fn\s+(?P<test>\w+)")
NODE = (".mjs", ".cjs", ".js", ".ts")
STEP = "the workflow step that runs it"
STEPS = {}
READ = ("/.github/", "*.sh", "*.py", "package.json")
ON_PURPOSE = re.compile(r"^Removes-test: (.+?)\s*$", re.M)
WORKFLOWS = ".github/workflows"


class Unreadable(Exception):
    """A join or a test file that this program cannot compare."""


def git(root, *arguments, given=None):
    done = subprocess.run(["git", *arguments], cwd=root, input=given, capture_output=True, check=False)
    if done.returncode:
        raise Unreadable(f"git {arguments[0]} failed: {done.stderr.decode(errors='replace').strip()}")
    return done.stdout


def python_tests(node, inside=""):
    """Return each test function below a node, with the class around it."""
    for child in ast.iter_child_nodes(node):
        if isinstance(child, ast.ClassDef):
            yield from python_tests(child, f"{inside}{child.name}.")
        elif isinstance(child, (ast.FunctionDef, ast.AsyncFunctionDef)):
            if child.name.startswith("test"):
                yield inside + child.name
        elif isinstance(child, (ast.stmt, ast.ExceptHandler)):
            yield from python_tests(child, inside)


def rust_tests(code):
    """Return each test function of a Rust file, with the modules around it in this file."""
    around = []
    for found in RUST.finditer(code):
        if found["test"]:
            yield "::".join([*filter(None, around), found["test"]])
        elif found["bracket"] == "}":
            del around[-1:]
        else:
            around.append(found["module"])


def node_title(written):
    """Return a title without its quotes and on one line."""
    title = re.sub(r"\\(['\"`])", r"\1", written[1:-1]) if written[0] in "'\"`" else written
    return " ".join(title.split())


def tests_of(name, text):
    """Return the tests that one file holds."""
    if name.endswith(".rs"):
        return list(rust_tests(rust_test_inventory.blank_literals(text)))
    if SHELL.search(name):
        return [Path(name).name]
    if not PLACE.search(name):
        return []
    if name.endswith(".py"):
        try:
            return list(python_tests(ast.parse(text)))
        except SyntaxError as error:
            raise Unreadable(f"{name} is no Python file: {error}") from error
    if name.endswith(NODE):
        return [node_title(title) for title in TITLE.findall(re.sub(r"(?m)^\s*//.*$", "", text))]
    return []


@lru_cache(None)
def tree(root, revision):
    """Return the content id of each file of a revision."""
    rows = git(root, "ls-tree", "-r", "-z", revision).decode().split("\0")
    return {row.partition("\t")[2]: row.split()[2] for row in rows if row.split()[1:2] == ["blob"]}


def contents(root, blobs):
    """Return the text of each content id, read by one Git process."""
    given, found, place = git(root, "cat-file", "--batch", given="".join(f"{blob}\n" for blob in blobs).encode()), {}, 0
    for blob in blobs:
        start = given.index(b"\n", place) + 1
        place = start + int(given[place:start].split()[2]) + 1
        found[blob] = given[start:place - 1].decode()
    return found


def listed(root, revisions):
    """Return the tests of each revision, only from the files that are not the same in all of them."""
    trees = [tree(root, revision) for revision in revisions]
    names = [name for name in sorted(set().union(*trees)) if name.endswith((*NODE, ".py", ".rs", ".sh"))
             and len({one.get(name) for one in trees}) > 1]
    read = contents(root, sorted({one[name] for one in trees for name in names if name in one}))
    known = {}
    found = [Counter() for _ in trees]
    for one, tests in zip(trees, found, strict=True):
        for name in names:
            if blob := one.get(name):
                if (name, blob) not in known:
                    known[name, blob] = tests_of(name, read[blob])
                tests.update((name, test) for test in known[name, blob])
    return found


def step_files(copy, revision):
    """Check a revision out in the copy and return the test files that its workflow steps name."""
    git(copy, "checkout", "--quiet", "--detach", revision)
    lister = runpy.run_path(str(ROOT / "scripts/list-unrun-tests.py"))
    try:
        patterns = lister["named_patterns"](lister["reached_texts"](copy), copy)
    except (ValueError, OSError, subprocess.CalledProcessError) as error:
        raise Unreadable(f"the workflow steps of {revision[:9]}: {error}") from error
    globs = [re.compile(translate(pattern)) for pattern in patterns if re.search(r"[*?\[]", pattern)]
    return Counter((name, STEP) for name in lister["tracked_files"](copy)
                   if (SHELL.search(name) or any(re.search(form, name) for form in lister["KINDS"].values()))
                   and (name in patterns or any(form.match(name) for form in globs)))


def stepped(root, revisions):
    """Return the test files that a workflow step names, for each revision. A revision is read once."""
    for revision in revisions:
        if not any(name.startswith(WORKFLOWS) for name in tree(root, revision)):
            STEPS[revision] = Counter()
    if new := list(dict.fromkeys(revision for revision in revisions if revision not in STEPS)):
        with tempfile.TemporaryDirectory() as folder:
            copy = Path(folder).resolve() / "side"
            git(root, "clone", "--quiet", "--shared", "--no-checkout", str(root), str(copy))
            git(copy, "sparse-checkout", "set", "--no-cone", *READ)
            STEPS.update({revision: step_files(copy, revision) for revision in new})
    return [STEPS[revision] for revision in revisions]


def wanted(base, ours, theirs):
    """Return what a join must keep: what one side alone added stays, and what one side alone removed goes."""
    return Counter({key: ours[key] if theirs[key] == base[key] else theirs[key] if ours[key] == base[key]
                    else min(ours[key], theirs[key]) for key in ours | theirs})


def alike(name, test):
    """Return what stays the same when a test moves to another file, class or module."""
    if test == STEP:
        return f"{STEP} {Path(name).name}"
    return re.split(r"(?:\.|::)(?=\w+$)", test)[-1] if name.endswith((".py", ".rs")) else test


def take(pool, wanted_test):
    """Remove one test that is like the wanted one from the pool and return it, or None."""
    found = min((one for one in pool if pool[one] and alike(*one) == alike(*wanted_test)), default=None)
    if found:
        pool[found] -= 1
    return found


def missing(keep, known, joined, end, removed, spent):
    """Return what is neither in the join, nor put back later, nor removed on purpose, nor moved to a new place."""
    absent = keep - joined - (end - joined)
    absent -= Counter({one: removed[" ".join(one)] for one in absent})
    if not absent:
        return []
    later = end - joined - known - spent
    for gone in (joined - end).elements():
        take(later, gone)
    pool = (joined - known - spent) + later
    lost = []
    for one in sorted(absent.elements()):
        if moved := take(pool, one):
            spent[moved] += 1
        else:
            lost.append(one)
    return lost


def lost(root, merge, end=None, spent=None):
    """Name each test and step that a merge commit lost and the end still lacks. Tests in spent account for no loss."""
    sides = git(root, "rev-list", "--parents", "-n", "1", merge).decode().split()[1:]
    if len(sides) != 2:
        raise Unreadable(f"{merge} joins {len(sides)} commits, not two")
    base = git(root, "merge-base", *sides).decode().strip()
    revisions = [base, *sides, merge, end or merge]
    spent = Counter() if spent is None else spent
    removed = Counter(ON_PURPOSE.findall(git(root, "log", "--format=%B", revisions[-1], "--not", *sides).decode()))
    for read in (listed, stepped):
        old, ours, theirs, joined, last = read(root, revisions)
        for name, test in missing(wanted(old, ours, theirs), old | ours | theirs, joined, last, removed, spent):
            having = " and ".join(side[:9] for side, tests in zip(sides, (ours, theirs), strict=True) if tests[name, test])
            yield f"{name}: {test} is in {having} and the join {merge[:9]} lost it"


def lost_since(root, revision, base):
    """Name what this revision lacks because of a join: its own, or one that the base does not hold."""
    end, *sides = git(root, "rev-list", "--parents", "-n", "1", revision).decode().split()
    merges = git(root, "rev-list", "--merges", "--reverse", f"{base}..{end}").decode().split()
    if len(sides) > 1 and end not in merges:
        merges.append(end)
    spent = Counter()
    return merges, [fault for merge in merges for fault in lost(root, merge, end, spent)]
