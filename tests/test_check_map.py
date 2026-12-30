"""Check that scripts/README.md names each program of a pull request, and none that is gone."""
import re
import runpy
import tempfile
import unittest
from pathlib import Path

EVERY_PULL_REQUEST = True
ROOT = Path(__file__).resolve().parents[1]
MAP = "scripts/README.md"
PARTS = "## What is in this directory"
FOLDERS = ("", "scripts", "tests", ".github/workflows")
PROGRAM = re.compile(r"[\w./*-]+\.(?:py|sh|mjs|ts|yml)(?![\w.])")
TEST = re.compile(r"test_[^/]*\.py|[^/]*\.test\.mjs")
STARTERS = ("python3 ", "bash ", "node ", "uv ", "source ", "pending_evidence.py ")
STEPS = runpy.run_path(str(ROOT / "scripts/pull_request_steps.py"))
SUITES = runpy.run_path(str(ROOT / "scripts/long-checks.py"))["SUITES"]


def places(root, name):
    """Return the files that a name in the map can mean."""
    return [path for folder in FOLDERS for path in (root / folder).glob(name)]


def option_known(option, files):
    """Say whether a program holds an option as a whole word."""
    form = re.compile(rf"(?<![\w-]){re.escape(option)}(?![\w-])")
    return any(form.search(path.read_text()) for path in files)


def command_faults(root, line):
    """Return each option in a line of the map that its program does not have."""
    known = [path for name in PROGRAM.findall(line) for path in places(root, name)]
    faults = []
    for span in re.findall(r"`([^`]+)`", line):
        files, rest = known, span
        if span.startswith(STARTERS) and (program := PROGRAM.search(span)):
            files, rest = places(root, program[0]), span[program.end():]
        elif not span.startswith("--"):
            continue
        faults += [f"{span}: no option {option}" for option in re.findall(r"--[a-z][\w-]*", rest)
                   if not option_known(option, files)]
    return faults


def cargo_faults(root, text):
    """Return each Cargo suite or program in the map that has no source file."""
    sources = {"test": "runtime/tests", "bin": "runtime/src/bin"}
    return [f"cargo --{kind} {name}: no such file"
            for kind, name in re.findall(r"`cargo [^`]*--(test|bin) ([\w-]+)", text)
            if not (root / sources[kind] / f"{name}.rs").is_file()]


def gone(root, text):
    """Return each program, option and suite in the map that no longer exists."""
    linked = re.sub(r"\]\((?:\.\./)*([^)]+)\)", r"] \1 ", text)
    faults = [f"{name}: no such program" for name in sorted(set(PROGRAM.findall(linked)))
              if not places(root, name)]
    faults += [fault for line in text.partition(PARTS)[0].splitlines()
               for fault in command_faults(root, line)]
    faults += [f"{suite}: no such suite" for suite in re.findall(r"suite=([\w-]+)", text)
               if suite not in SUITES]
    return faults + cargo_faults(root, text)


def started(root):
    """Return the programs that a step of a pull request starts, without the test files."""
    reading = STEPS["read"](root, [])
    commands = [command for step in reading.every for block in step.blocks
                for command in STEPS["programs"](block)]
    names = {name.removeprefix("./") for command in commands for name in PROGRAM.findall(command)}
    return {name for name in names if "*" not in name and not TEST.fullmatch(Path(name).name)}


def absent(root, text):
    """Return the programs of a pull request that the map does not name outside its list of parts."""
    named = {path.relative_to(root).as_posix()
             for name in PROGRAM.findall(text.partition(PARTS)[0]) if "*" not in name
             for path in places(root, name)}
    return sorted(started(root) - named)


class CheckMap(unittest.TestCase):
    def setUp(self):
        self.text = (ROOT / MAP).read_text()

    def test_the_map_is_true_and_complete(self):
        self.assertEqual(gone(ROOT, self.text), [])
        self.assertEqual(absent(ROOT, self.text), [])
        self.assertLessEqual(len(self.text.splitlines()), 120)

    def test_a_program_that_is_gone_is_found_wherever_the_map_names_it(self):
        names = {name for name in PROGRAM.findall(self.text) if "*" not in name}
        self.assertGreater(len(names), 40)
        for name in sorted(names):
            with self.subTest(name):
                old = Path(name).name
                self.assertTrue(gone(ROOT, self.text.replace(old, f"gone-{old}")))

    def test_an_option_a_suite_and_a_cargo_name_that_are_gone_are_found(self):
        for old, new, fault in (
            ("pending_evidence.py --renew", "pending_evidence.py --renewed", "no option --renewed"),
            ("`--library`", "`--librarian`", "no option --librarian"),
            ("suite=published-theorems", "suite=theorems", "theorems: no such suite"),
            ("--test structured_cells", "--test cells", "cargo --test cells: no such file"),
            ("--bin noctium-replay", "--bin replay", "cargo --bin replay: no such file"),
        ):
            with self.subTest(new):
                self.assertIn(old, self.text)
                self.assertIn(fault, "\n".join(gone(ROOT, self.text.replace(old, new))))

    def test_each_program_of_a_pull_request_must_be_in_the_map(self):
        programs = started(ROOT)
        self.assertLessEqual({"scripts/check-branding.py", "scripts/build-site.py",
                              "tests/example-tests.sh", "scripts/required-checks.py"}, programs)
        for name in sorted(programs):
            with self.subTest(name):
                short = Path(name).name
                self.assertIn(name, absent(ROOT, self.text.replace(short, "")))

    def test_a_new_step_is_found_and_a_name_in_the_list_of_parts_is_not_enough(self):
        with tempfile.TemporaryDirectory() as folder:
            root = Path(folder)
            for name in ("scripts/check-new.py", "tests/test_new.py"):
                (root / name).parent.mkdir(parents=True, exist_ok=True)
                (root / name).touch()
            flow = root / ".github/workflows/new.yml"
            flow.parent.mkdir(parents=True)
            flow.write_text("on:\n  pull_request:\njobs:\n  new:\n    runs-on: ubuntu-24.04\n"
                            "    steps:\n      - run: |\n          python3 -B scripts/check-new.py\n"
                            "          python3 -B tests/test_new.py\n")
            self.assertEqual(absent(root, f"{PARTS}\n`check-new.py`"), ["scripts/check-new.py"])
            self.assertEqual(absent(root, f"`check-new.py`\n{PARTS}"), [])
            (root / "scripts/check-new.py").unlink()
            self.assertEqual(absent(root, f"`check-new.py`\n{PARTS}"), ["scripts/check-new.py"])


if __name__ == "__main__":
    unittest.main()
