"""Lose tests in joins by hand, in a small repository."""
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

EVERY_PULL_REQUEST = True
ROOT = Path(__file__).resolve().parents[1]
CASE = "import unittest\n\n\nclass A(unittest.TestCase):\n    def test_old(self):\n        pass\n"
MORE = "\n    def test_new(self):\n        pass\n"
PYTHON = "tests/test_a.py"
OLD = {PYTHON: CASE, "tests/a.test.mjs": "test('old', () => {});\n", "runtime/src/a.rs": "#[test]\nfn old() {}\n",
       "tests/new.sh": None}
NEW = {PYTHON: CASE + MORE, "tests/a.test.mjs": OLD["tests/a.test.mjs"] + "for (const x of y) test(`new, ${x}`, () => {});\n",
       "runtime/src/a.rs": OLD["runtime/src/a.rs"] + '#[test]\n#[ignore = "x"]\nfn new() {}\n', "tests/new.sh": "true\n"}
FAULTS = ("runtime/src/a.rs: new", "tests/a.test.mjs: `new, ${x}`", "tests/new.sh: new.sh", f"{PYTHON}: A.test_new")


class LostTests(unittest.TestCase):
    def git(self, *arguments):
        done = subprocess.run(["git", "-c", "user.name=T", "-c", "user.email=t@example.invalid", *arguments],
                              cwd=self.root, capture_output=True, text=True)
        self.assertEqual(done.returncode, 0, done.stdout + done.stderr)
        return done.stdout.strip()

    def commit(self, files, message="change"):
        for name, text in files.items():
            path = self.root / name
            path.parent.mkdir(parents=True, exist_ok=True)
            path.unlink(missing_ok=True) if text is None else path.write_text(text)
        self.git("add", "-A")
        self.git("commit", "-q", "--allow-empty", "-m", message)

    def join(self, before, ours, theirs, result, message="join"):
        """Give two branches these files after a common start, and join them with this result."""
        self.root = Path(self.enterContext(tempfile.TemporaryDirectory())).resolve()
        self.git("init", "-q", "-b", "next")
        self.commit(before)
        self.git("switch", "-q", "-c", "work")
        self.commit(ours, "ours")
        self.git("switch", "-q", "next")
        self.commit(theirs, "theirs")
        self.git("switch", "-q", "work")
        self.git("merge", "-q", "--no-ff", "--no-commit", "-s", "ours", "next")
        self.commit(result, message)

    def run_lost(self, since="next"):
        return subprocess.run([sys.executable, "-B", ROOT / "scripts/join-next.py", "--lost", "HEAD", "--since", since],
                              cwd=self.root, capture_output=True, text=True)

    def lost(self, *faults, since="next"):
        done = self.run_lost(since)
        self.assertEqual(done.stderr, "")
        self.assertEqual([line.partition(" is in ")[0] for line in done.stdout.splitlines()[:-1]],
                         [f"LOST {fault}" for fault in faults])
        self.assertEqual(done.returncode, bool(faults), done.stdout)
        return done.stdout

    def test_a_new_test_of_one_side_is_lost_until_it_is_back(self):
        for ours, theirs, side in ((NEW, {}, "HEAD^1"), ({}, NEW, "HEAD^2")):
            with self.subTest(side):
                self.join(OLD, ours, theirs, OLD)
                self.assertEqual(self.lost(*FAULTS).count(f" is in {self.git('rev-parse', side)[:9]} and the join "), 4)
                self.commit(NEW)
                self.lost()

    def test_an_old_test_of_both_sides_is_lost(self):
        self.join(NEW, {}, {}, OLD)
        self.lost(*FAULTS)
        self.join(NEW, {}, {}, {})
        self.lost()

    def test_a_test_that_one_side_removed_is_not_lost(self):
        for ours, theirs in ((OLD, {}), ({}, OLD)):
            self.join(NEW, ours, theirs, OLD)
            self.lost()

    def test_a_test_that_moved_is_not_lost(self):
        self.join({PYTHON: CASE}, {PYTHON: CASE + MORE}, {},
                  {PYTHON: CASE, "tests/test_b.py": (CASE + MORE).replace("class A", "class B")})
        self.lost()

    def test_one_of_two_tests_with_the_same_title(self):
        name, one = "tests/a.test.mjs", "test('same', () => {});\n"
        self.join({name: one}, {name: one * 2}, {}, {name: one})
        self.lost(f"{name}: 'same'")

    def test_text_that_only_looks_like_a_test(self):
        self.join(OLD, NEW, {}, {PYTHON: f'{CASE}\n    TEXT = """{MORE}"""\n',
                                 "tests/a.test.mjs": "test('old', () => {});\n// test(`new, ${x}`, () => {});\n",
                                 "runtime/src/a.rs": "#[test]\nfn old() {}\n// #[test] fn new() {}\n"})
        self.lost(*(fault for fault in FAULTS if ".sh" not in fault))

    def test_a_removal_in_a_join_needs_its_line(self):
        for test, faults in (("A.test_new", ()), ("A.test_old", FAULTS[-1:])):
            with self.subTest(test):
                self.join({PYTHON: CASE}, {PYTHON: CASE + MORE}, {}, {PYTHON: CASE},
                          f"join\n\nRemoves-test: {PYTHON} {test}")
                self.lost(*faults)

    def test_an_earlier_join_of_the_branch(self):
        self.join({PYTHON: CASE}, {PYTHON: CASE + MORE}, {}, {PYTHON: CASE})
        self.commit({"later.txt": "later\n"})
        self.lost(FAULTS[-1])
        self.lost(since="HEAD")

    def test_a_test_file_that_nobody_can_read(self):
        self.join({}, {PYTHON: CASE}, {}, {PYTHON: "<<<<<<< ours\n"})
        done = self.run_lost()
        self.assertEqual(done.returncode, 1)
        self.assertRegex(done.stderr, f"^NOT COMPARED. {PYTHON} is no Python file")


if __name__ == "__main__":
    unittest.main()
