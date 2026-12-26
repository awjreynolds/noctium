"""Every file, folder and Rust test program that a workflow names must be in Git."""
import fnmatch
import re
import subprocess
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
WORKFLOWS = ROOT / ".github/workflows"
WORD = re.compile(r"[A-Za-z0-9_.*?/-]+")
PROGRAM = re.compile(r"--test[ =]([A-Za-z0-9_]+)(?![\w./-])")
LOOP = re.compile(r"for (\w+) in ([\w. -]+); do")
VARIABLE = re.compile(r"(?<=[\w/])\$\{\w+\}")
MADE_BY_JOB = ("runtime/target", "sdk/typescript/node_modules", "scripts/zkir/node_modules")


def tracked():
    listing = subprocess.run(["git", "ls-files"], cwd=ROOT, capture_output=True, text=True,
                             check=True)
    return set(listing.stdout.splitlines())


def fill_loops(text):
    """Write ${name} as {a,b} after `for name in a b; do`, up to the next loop with that name."""
    start, *loops = LOOP.split(text)
    known, parts = {}, [start]
    for name, words, body in zip(loops[::3], loops[1::3], loops[2::3]):
        known[name] = words.split()
        for variable, values in known.items():
            choice = values[0] if len(values) == 1 else "{" + ",".join(values) + "}"
            body = body.replace(f"${{{variable}}}", choice)
        parts += [words, body]
    return "".join(parts)


def expand(text):
    """Write out one level of shell braces, such as a/{b,c}.mjs."""
    if found := re.search(r"([\w./*-]*)\{([\w.*,/-]+,[\w.*,/-]*)\}([\w./*-]*)", text):
        words = " ".join(found[1] + part + found[3] for part in found[2].split(","))
        return expand(text[:found.start()] + words + text[found.end():])
    return text


def missing(text, files):
    """Return the paths and test programs in a workflow that no tracked file matches."""
    folders = {str(parent) for name in files for parent in Path(name).parents}
    top = {name.split("/")[0] for name in files if "/" in name}
    lost = set()
    for line in expand(VARIABLE.sub("*", fill_loops(text))).splitlines():
        if "hashFiles(" in line:
            continue
        for found in WORD.finditer(line):
            word, before = found[0].rstrip("./").removeprefix("./"), line[:found.start()]
            if "/" not in word or word.split("/")[0] not in top:
                continue
            if before.endswith(("$", "}", "/", "@", "~", "=!")):
                continue
            if word.startswith(MADE_BY_JOB) or word in files or word in folders:
                continue
            if "*" not in word or not any(fnmatch.fnmatch(name, word) for name in files):
                lost.add(word)
    programs = {Path(name).stem for name in files if re.fullmatch(r"runtime/tests/\w+\.rs", name)}
    return lost | {f"--test {name}" for name in PROGRAM.findall(text) if name not in programs}


class WorkflowFiles(unittest.TestCase):
    def test_every_named_file_is_in_git(self):
        files, lost = tracked(), {}
        for workflow in sorted(WORKFLOWS.glob("*.yml")):
            if names := missing(workflow.read_text(), files):
                lost[workflow.name] = sorted(names)
        self.assertEqual(lost, {})

    def test_a_missing_name_is_reported(self):
        files = {"scripts/a.py", "scripts/b/c.sh", "runtime/tests/counter.rs"}
        for text, lost in [
            ("run: python3 -B scripts/a.py", set()),
            ("run: python3 -B scripts/z.py", {"scripts/z.py"}),
            ("run: python3 -B ./scripts/a.py", set()),
            ("run: python3 -B ./scripts/z.py", {"scripts/z.py"}),
            ("run: python3 -B scripts/b/", set()),
            ("run: python3 -B scripts/*.py", set()),
            ("run: python3 -B scripts/*.mjs", {"scripts/*.mjs"}),
            ("run: node scripts/{a,z}.py", {"scripts/z.py"}),
            ('run: cat "$WORK/scripts/z.py"', set()),
            ('run: python3 -B "scripts/${suite}.py"', set()),
            ('run: python3 -B "scripts/a${suite}.py"', set()),
            ('run: python3 -B "scripts/z${suite}.py"', {"scripts/z*.py"}),
            ("for s in a z; do python3 scripts/${s}.py; done", {"scripts/z.py"}),
            ("for s in a; do python3 scripts/${s}.py; done\n"
             "for s in z; do cat scripts/${s}.py; done", {"scripts/z.py"}),
            ("key: ${{ hashFiles('scripts/z.py') }}", set()),
            ("run: node --test scripts/a.py", set()),
            ("run: cargo test --test counter", set()),
            ("run: cargo test --test map", {"--test map"}),
        ]:
            with self.subTest(text=text):
                self.assertEqual(missing(text, files), lost)


if __name__ == "__main__":
    unittest.main()
