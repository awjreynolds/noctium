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
FAULTS = ("runtime/src/a.rs: new", "tests/a.test.mjs: new, ${x}", "tests/new.sh: new.sh", f"{PYTHON}: A.test_new")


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
        self.lost(f"{name}: same")

    def test_text_that_only_looks_like_a_test(self):
        self.join(OLD, NEW, {}, {PYTHON: f'{CASE}\n    TEXT = """{MORE}"""\n',
                                 "tests/a.test.mjs": "test('old', () => {});\n// test(`new, ${x}`, () => {});\n",
                                 "runtime/src/a.rs": "#[test]\nfn old() {}\n// #[test] fn new() {}\n"})
        self.lost(*(fault for fault in FAULTS if ".sh" not in fault))

    def test_a_surplus_copy_at_the_old_path_is_no_move(self):
        moved, other = "tests/test_b.py", CASE.replace("class A", "class X")
        self.join({PYTHON: CASE}, {PYTHON: None, moved: CASE}, {PYTHON: CASE + other.partition("unittest")[2]},
                  {PYTHON: CASE, moved: CASE})
        self.lost(f"{PYTHON}: X.test_old")

    def test_one_surviving_test_accounts_for_one_loss(self):
        first, second, third, last = (f"tests/test_{name}.py" for name in "abcd")
        made = {name: CASE.replace("class A", f"class {name[11].upper()}") for name in (first, second, third, last)}
        self.join({}, {first: made[first], second: made[second]}, {}, {first: None, second: None, third: made[third]})
        self.lost(f"{second}: B.test_old")
        self.commit({third: None, last: made[third]})
        self.lost(f"{second}: B.test_old")
        self.commit({first: made[first], second: made[second]})
        self.lost()

    def test_a_survivor_of_one_join_accounts_for_no_loss_of_the_next(self):
        first, second, third = (f"tests/test_{name}.py" for name in "abc")
        self.join({}, {first: CASE}, {}, {first: None})
        self.git("switch", "-q", "next")
        self.commit({second: CASE})
        self.git("branch", "-f", "later")
        self.git("switch", "-q", "work")
        self.git("merge", "-q", "--no-ff", "--no-commit", "-s", "ours", "later")
        self.commit({}, "second join")
        self.commit({third: CASE})
        self.lost(f"{second}: A.test_old", since="next~1")

    def test_the_same_name_in_two_rust_modules(self):
        name, both = "runtime/src/a.rs", [f"mod {one} {{\n    #[test]\n    fn works() {{ if true {{}} }}\n}}\n" for one in "ab"]
        last = "#[test]\nfn works() {}\n"
        self.join({}, {name: both[0] + last}, {name: both[1] + last}, {name: both[0] + last})
        self.lost(f"{name}: b::works")
        self.join({}, {name: "".join(both)}, {}, {name: None}, f"join\n\nRemoves-test: {name} a::works")
        self.lost(f"{name}: b::works")
        self.join({}, {name: both[0]}, {}, {name: None, "runtime/src/b.rs": last})
        self.lost()

    def test_other_forms_of_a_node_test(self):
        for name, text in (("tests/a.test.mjs", "test ('works', () => {});\n"), ("tests/a.test.cjs", "test('works', () => {});\n"),
                           ("tests/a.test.cjs", "require('node:test')('works', () => {});\n")):
            with self.subTest(text):
                self.join({}, {name: text}, {}, {name: None})
                self.lost(f"{name}: works")

    def test_the_same_title_in_other_quotes(self):
        name = "tests/a.test.mjs"
        self.join({}, {name: r"test('it\'s a', () => {});"}, {}, {name: 'test("it\'s a", () => {});'})
        self.lost()

    def test_a_node_title_moves_only_as_a_whole(self):
        self.join({}, {"tests/a.test.mjs": "test('reads a.json', () => {});"}, {},
                  {"tests/a.test.mjs": "test('writes b.json', () => {});"})
        self.lost("tests/a.test.mjs: reads a.json")

    def test_a_line_excuses_one_test_and_before_moves(self):
        name, one = "tests/a.test.mjs", "test('same', () => {});\n"
        line = f"Removes-test: {name} same"
        for lines, faults in ((line, [f"{name}: same"]), (f"{line}\n{line}", [])):
            self.join({}, {name: one * 2}, {}, {name: None}, f"join\n\n{lines}")
            self.lost(*faults)
        first, second = "tests/test_a.py", "tests/test_b.py"
        self.join({}, {first: CASE, second: CASE.replace("class A", "class B")}, {},
                  {first: None, second: CASE.replace("class A", "class C")}, f"join\n\nRemoves-test: {first} A.test_old")
        self.lost()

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
