"""Join two branches that both changed a page, in a small repository with a site of its own."""
import hashlib
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

EVERY_PULL_REQUEST = True
ROOT = Path(__file__).resolve().parents[1]
LIST, SITE, PAGE = "docs/compatibility/pending-evidence.json", "site/reviewed.json", "docs/guide/owner.md"
OPEN = "docs/open.md"
COMPARED, PROGRAM = "tests/compact/comparisons.json", "scripts/proofs/replay.sh"
NOTED = "docs/development/run.txt"
LINES = "".join(f"line {number}\n" for number in range(9))
BUILD = '''import hashlib, json
from pathlib import Path
ROOT = Path(__file__).resolve().parents[1]
def render():
    menu = (ROOT / "site/menu.txt").read_text()
    return {f"{page.stem}/index.html": menu + page.read_text() for page in sorted((ROOT / "docs/guide").glob("*.md"))}
def digests(files):
    return {name: hashlib.sha256(text.encode()).hexdigest() for name, text in files.items()}
if __name__ == "__main__":
    found, read = digests(render()), json.loads((ROOT / "site/reviewed.json").read_text())
    if wrong := [name for name in found if found[name] != read.get(name)]:
        raise SystemExit(f"claim without reviewed row on {wrong}")
'''


RECORD = "docs/review/published-statements.json"
SOURCES = "docs/review/published-sources.txt"
STALE = "python3 -B scripts/proofs/published-statements.py --write"
FLOW = "jobs:\n  one:\n    steps:\n      - run: python3 -B -m unittest {}\n"


class JoinNext(unittest.TestCase):
    def setUp(self):
        folder = tempfile.TemporaryDirectory()
        self.addCleanup(folder.cleanup)
        self.root = Path(folder.name).resolve()
        self.git("init", "-q", "-b", "next")
        self.git("config", "user.name", "Test")
        self.git("config", "user.email", "test@example.invalid")
        rows = [{"record": name, "step": "R1", "reason": "no run"} for name in ("run:R1", "run:R5")]
        self.write({"scripts/build-site.py": BUILD, "site/menu.txt": "Owner\n", "other.txt": "one\n",
                    PAGE: "# Owner\n\nFirst.\n\nSecond.\n\nThird.\n", "docs/guide/localnet.md": "# Local\n\nNode.\n",
                    OPEN: "# Open\n\nOne.\n\nTwo.\n\nThree.\n"})
        self.table(lambda table: table.update(reviewed={}, pending=[
            {"record": OPEN, "step": "R2", "reason": "not read", "digest": ""}, *rows]))
        self.read()
        self.commit("base")
        self.git("branch", "work")

    def git(self, *arguments):
        done = subprocess.run(["git", *arguments], cwd=self.root, capture_output=True, text=True)
        self.assertEqual(done.returncode, 0, done.stdout + done.stderr)
        return done.stdout.strip()

    def write(self, files):
        for name, text in files.items():
            path = self.root / name
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(text)

    def table(self, change=None):
        path = self.root / LIST
        table = json.loads(path.read_text()) if path.is_file() else {}
        if change:
            change(table)
            self.write({LIST: json.dumps(table, indent=2) + "\n"})
        return table

    def sha(self, name):
        return hashlib.sha256((self.root / name).read_bytes()).hexdigest()

    def read(self):
        def renew(table):
            table["reviewed"] = {f"docs/guide/{page.name}": self.sha(f"docs/guide/{page.name}")
                                 for page in sorted((self.root / "docs/guide").glob("*.md"))}
            next(row for row in table["pending"] if row["record"] == OPEN)["digest"] = self.sha(OPEN)
        self.table(renew)
        code = ("import json, runpy; s = runpy.run_path('scripts/build-site.py'); "
                "print(json.dumps(s['digests'](s['render']()), indent=2))")
        done = subprocess.run([sys.executable, "-B", "-c", code], cwd=self.root, capture_output=True, text=True,
                              check=True)
        self.write({SITE: done.stdout})

    def commit(self, message):
        self.git("add", "-A")
        self.git("commit", "-q", "-m", message)

    def change(self, branch, *replacements, read=True, table=None):
        self.git("switch", "-q", branch)
        for name, old, new in replacements:
            text = (self.root / name).read_text()
            self.assertIn(old, text)
            self.write({name: text.replace(old, new)})
        if table:
            self.table(table)
        if read:
            self.read()
        self.commit(f"change {branch}")

    def join(self):
        self.git("switch", "-q", "work")
        head = self.git("rev-parse", "HEAD")
        done = subprocess.run([sys.executable, "-B", ROOT / "scripts/join-next.py", "next"], cwd=self.root,
                              capture_output=True, text=True)
        self.assertEqual(self.git("status", "--porcelain"), "")
        self.assertEqual(len(self.git("worktree", "list").splitlines()), 1)
        return done, head

    def refused(self, *messages):
        done, head = self.join()
        self.assertEqual(done.returncode, 1, done.stdout + done.stderr)
        for message in ("NOT JOINED", *messages):
            self.assertIn(message, done.stderr)
        self.assertNotIn("Traceback", done.stderr)
        self.assertEqual(self.git("rev-parse", "HEAD"), head)

    def accepted(self):
        done, _ = self.join()
        self.assertEqual(done.returncode, 0, done.stderr)
        self.git("merge-base", "--is-ancestor", "next", "HEAD")
        subprocess.run([sys.executable, "-B", "scripts/build-site.py"], cwd=self.root, check=True)
        for name, value in self.table()["reviewed"].items():
            self.assertEqual(value, self.sha(name), name)
        return {row["record"]: row for row in self.table()["pending"]}

    def test_two_paragraphs_of_one_page(self):
        self.change("next", (PAGE, "First.", "First, by next."), (OPEN, "One.", "One, by next."))
        self.change("work", (PAGE, "Third.", "Third, by work."), (OPEN, "Three.", "Three, by work."))
        self.assertEqual(subprocess.run(["git", "merge", "next"], cwd=self.root, capture_output=True).returncode, 1)
        self.git("merge", "--abort")
        rows = self.accepted()
        self.assertEqual((self.root / PAGE).read_text(), "# Owner\n\nFirst, by next.\n\nSecond.\n\nThird, by work.\n")
        self.assertEqual(rows[OPEN]["digest"], self.sha(OPEN))

    def test_a_new_page_in_the_menu_and_a_changed_page(self):
        self.write({"docs/guide/allowance.md": "# Allowance\n"})
        self.change("next", ("site/menu.txt", "Owner\n", "Owner\nAllowance\n"))
        self.change("work", (PAGE, "Third.", "Third, by work."))
        self.accepted()

    def test_the_same_paragraph(self):
        for name, old in ((PAGE, "Second."), (OPEN, "Two."), ("site/menu.txt", "Owner")):
            with self.subTest(name):
                self.setUp()
                self.change("next", (name, old, "By next."))
                self.change("work", (name, old, "By work."))
                self.refused(f'{name}: both sides changed "{old}"')

    def test_two_lines_of_one_paragraph_that_git_would_join(self):
        long = "\n".join(f"Line {number}." for number in range(9))
        self.change("next", (PAGE, "Second.", long))
        self.git("branch", "-f", "work", "next")
        self.change("next", (PAGE, "Line 0.", "Line 0, by next."))
        self.change("work", (PAGE, "Line 8.", "Line 8, by work."))
        self.refused(f'{PAGE}: both sides changed "Line 0.')

    def test_two_new_paragraphs_at_one_place(self):
        self.change("next", (PAGE, "Second.\n", "Second.\n\nNew by next.\n"))
        self.change("work", (PAGE, "Second.\n", "Second.\n\nNew by work.\n"))
        self.refused(f'{PAGE}: both sides added text after "Second."')

    def test_the_same_change_on_both_sides(self):
        for name, old in ((PAGE, "Second."), (OPEN, "Two."), ("site/menu.txt", "Owner")):
            with self.subTest(name):
                self.setUp()
                self.change("next", (name, old, "By both."), ("other.txt", "one", "two"))
                self.change("work", (name, old, "By both."))
                self.accepted()
                self.assertEqual((self.root / name).read_text().count("By both."), 1)

    def test_the_same_new_paragraph_at_one_place(self):
        self.change("next", (PAGE, "Second.\n", "Second.\n\nNew by both.\n"))
        self.change("work", (PAGE, "Second.\n", "Second.\n\nNew by both.\n"), (PAGE, "First.", "First, by work."))
        self.accepted()
        self.assertEqual((self.root / PAGE).read_text().count("New by both."), 1)

    def test_the_same_new_paragraph_before_and_after_the_first_one(self):
        self.change("next", (PAGE, "# Owner\n", "Both.\n\n# Owner\n"))
        self.change("work", (PAGE, "# Owner\n", "# Owner\n\nBoth.\n"))
        self.refused(f'{PAGE}: both sides added text after "# Owner"')

    def test_one_side_changed_more_than_the_other(self):
        self.change("next", (PAGE, "First.\n\nSecond.", "By both.\n\nAlso by next."))
        self.change("work", (PAGE, "First.", "By both."))
        self.refused(f'{PAGE}: both sides changed "First."')

    def test_a_page_that_nobody_read(self):
        for branch, name in (("next", "next"), ("work", "this branch")):
            for read in (LIST, SITE):
                with self.subTest(branch=branch, renewed=read):
                    self.setUp()
                    self.git("switch", "-q", branch)
                    before = {file: (self.root / file).read_text() for file in (LIST, SITE)}
                    self.write({PAGE: (self.root / PAGE).read_text().replace("First.", "Unread.")})
                    self.read()
                    self.write({file: text for file, text in before.items() if file != read})
                    self.commit("unread")
                    self.change("work" if branch == "next" else "next", (PAGE, "Third.", "Third, read."))
                    self.refused(f"{name}: nobody read this", "owner")

    def test_another_file_conflicts(self):
        self.change("next", ("other.txt", "one", "two"))
        self.change("work", ("other.txt", "one", "three"))
        self.refused("these files conflict: other.txt")

    def test_entries_that_are_no_page(self):
        def reason(name, text):
            return lambda table: next(r for r in table["pending"] if r["record"] == name).update(reason=text)

        self.change("next", table=reason("run:R1", "by next"))
        self.change("work", table=lambda table: (reason("run:R5", "by work")(table), table["pending"].insert(
            2, {"record": "run:R3", "step": "R3", "reason": "new"})))
        rows = self.accepted()
        self.assertEqual({name: row["reason"] for name, row in rows.items()},
                         {OPEN: "not read", "run:R1": "by next", "run:R3": "new", "run:R5": "by work"})
        self.assertEqual(list(rows), [OPEN, "run:R1", "run:R3", "run:R5"])
        self.change("next", table=reason("run:R5", "by next too"))
        self.change("work", table=reason("run:R5", "by work again"))
        self.refused("both sides changed run:R5")

    def files(self, *names, made=(), step="R16-review", listed="reviewed"):
        """List these files on both branches as read or open, with the steps that make some of them."""
        self.git("switch", "-q", "next")
        graph = {"R9": {"outputs": list(made)}, "R16-review": {"outputs": []}}
        self.write({"scripts/evidence-graph.json": json.dumps(graph),
                    "scripts/evidence-keep.json": json.dumps({"input": [COMPARED, NOTED], "pin owner": [PROGRAM]}),
                    "scripts/proofs/unchecked-assumptions.json": "{}"})
        self.write(dict.fromkeys(names, LINES))
        self.renew(*names, listed=listed, step=step)
        self.commit("files with a digest")
        self.git("branch", "-f", "work", "next")

    def renew(self, *names, listed="reviewed", step="R16-review"):
        """Write the digest of each file into one part of the list and take it out of the other."""
        def change(table):
            table["pending"] = [row for row in table["pending"] if row["record"] not in names]
            for name in names:
                table["reviewed"].pop(name, None)
                if listed == "reviewed":
                    table["reviewed"][name] = self.sha(name)
                else:
                    table["pending"].append({"record": name, "step": step, "reason": "not read",
                                             "digest": self.sha(name)})
        self.table(change)

    def edit(self, branch, name, old, **entry):
        """Change one line of a file on one branch and write its digest."""
        self.git("switch", "-q", branch)
        self.write({name: (self.root / name).read_text().replace(old, f"{old} by {branch}")})
        self.renew(name, **entry)
        self.commit(f"change {name} on {branch}")

    def test_a_file_that_git_joined_and_two_new_digests(self):
        for name in (COMPARED, PROGRAM):
            for listed in ("reviewed", "pending"):
                with self.subTest(name=name, listed=listed):
                    self.setUp()
                    self.files(name, listed=listed)
                    self.edit("next", name, "line 0", listed=listed)
                    self.edit("work", name, "line 8", listed=listed)
                    rows = self.accepted()
                    text = (self.root / name).read_text()
                    self.assertIn("line 0 by next", text)
                    self.assertIn("line 8 by work", text)
                    table = self.table()
                    self.assertEqual(name in table["reviewed"], listed == "reviewed")
                    self.assertEqual(table["reviewed"].get(name) or rows[name]["digest"], self.sha(name))

    def test_a_digest_that_a_side_opened(self):
        for opened in (("next",), ("work",), ("next", "work")):
            with self.subTest(opened=opened):
                self.setUp()
                self.files(COMPARED)
                for branch, line in (("next", "line 0"), ("work", "line 8")):
                    self.edit(branch, COMPARED, line, listed="pending" if branch in opened else "reviewed")
                self.refused(f"{LIST}: both sides changed {COMPARED}")

    def test_a_file_that_git_could_not_join(self):
        self.files(COMPARED)
        self.edit("next", COMPARED, "line 4")
        self.edit("work", COMPARED, "line 4")
        self.refused(f"these files conflict: {COMPARED}")

    def test_a_record_that_a_run_produced(self):
        for made, step, listed in (((PROGRAM,), "R16-review", "reviewed"), ((), "R9", "pending")):
            with self.subTest(made=made, step=step):
                self.setUp()
                self.files(PROGRAM, made=made, step=step, listed=listed)
                self.edit("next", PROGRAM, "line 0", step=step, listed=listed)
                self.edit("work", PROGRAM, "line 8", step=step, listed=listed)
                self.refused(f"{LIST}: both sides changed {PROGRAM}")

    def test_an_input_that_is_not_known_as_written_by_people(self):
        self.files(NOTED)
        self.edit("next", NOTED, "line 0")
        self.edit("work", NOTED, "line 8")
        self.refused(f"{LIST}: both sides changed {NOTED}")

    def test_a_digest_that_does_not_fit_its_side(self):
        for branch in ("next", "work"):
            with self.subTest(branch):
                self.setUp()
                self.files(COMPARED)
                self.edit("next", COMPARED, "line 0")
                self.edit("work", COMPARED, "line 8")
                self.git("switch", "-q", branch)
                self.table(lambda table: table["reviewed"].update({COMPARED: "0" * 64}))
                self.commit("a wrong digest")
                self.refused(f"{LIST}: both sides changed {COMPARED}")

    def test_an_entry_that_one_side_removed(self):
        self.change("next", table=lambda table: table["pending"].pop())
        self.change("work", (PAGE, "Third.", "Third, by work."))
        self.assertEqual(list(self.accepted()), [OPEN, "run:R1"])

    def test_a_page_whose_reason_changed_on_both_sides(self):
        for branch in ("next", "work"):
            self.change(branch, table=lambda table: table["pending"][0].update(reason=f"by {branch}"))
        self.refused(f"both sides changed {OPEN}")

    def test_a_join_that_loses_the_step_of_a_test_file(self):
        flow, new = ".github/workflows/ci.yml", "tests/test_ab.py"
        self.git("switch", "-q", "next")
        self.write({"tests/test_a.py": "", flow: FLOW.format("tests/test_a*.py")})
        self.commit("one step for all")
        self.git("branch", "-f", "work", "next")
        self.change("next", (flow, "test_a*", "test_a"))
        self.write({new: ""})
        self.git("switch", "-q", "work")
        self.commit("a new test")
        self.refused(f"{new}: the workflow step that runs it is in ")
        self.git("merge", "-q", "--no-edit", "next")
        done = subprocess.run([sys.executable, "-B", ROOT / "scripts/join-next.py", "--lost", "HEAD", "--since", "next"],
                              cwd=self.root, capture_output=True, text=True)
        self.assertEqual(done.returncode, 1, done.stderr)
        self.assertEqual(done.stdout.count("LOST "), 1, done.stdout)

    def test_the_step_of_another_file_is_no_move(self):
        flow, names = ".github/workflows/ci.yml", ("tests/test_a.py", "tests/test_b.py")
        self.git("switch", "-q", "next")
        self.write({name: "" for name in names})
        self.commit("two tests")
        self.git("branch", "-f", "work", "next")
        self.write({flow: FLOW.format(names[0])})
        self.commit("a step")
        self.git("switch", "-q", "work")
        self.git("merge", "-q", "--no-ff", "--no-commit", "next")
        self.write({flow: FLOW.format(names[1])})
        self.commit("join")
        done = subprocess.run([sys.executable, "-B", ROOT / "scripts/join-next.py", "--lost", "HEAD", "--since", "next"],
                              cwd=self.root, capture_output=True, text=True)
        self.assertEqual((done.returncode, done.stdout.count(f"LOST {names[0]}: ")), (1, 1), done.stdout + done.stderr)

    def test_a_page_with_an_accent_in_its_name(self):
        page = "docs/guide/café.md"
        self.git("switch", "-q", "next")
        self.write({page: "# Café\n\nFirst.\n"})
        self.read()
        self.commit("a page")
        self.git("branch", "-f", "work", "next")
        for branch in ("next", "work"):
            self.change(branch, (page, "First.", f"First, by {branch}."))
        self.refused(f'{page}: both sides changed "First."')

    def test_a_step_that_one_side_removed(self):
        flow, name = ".github/workflows/ci.yml", "tests/test_ab.py"
        self.git("switch", "-q", "next")
        self.write({"tests/test_a.py": "", name: "", flow: FLOW.format("tests/test_a*.py")})
        self.commit("one step for all")
        self.git("branch", "-f", "work", "next")
        self.change("next", (flow, "test_a*", "test_a"))
        self.change("work", (PAGE, "Third.", "Third, by work."))
        self.accepted()

    def record(self, branch, source, *names, **changes):
        rows = [{"statement": [name], "premises": ["Eq"], "name": name, "fingerprint": "0", "axioms": ["propext"]}
                for name in names]
        for key, (name, value) in changes.items():
            next(row for row in rows if row["name"] == name)[key] = value
        self.git("switch", "-q", branch)
        self.write({RECORD: json.dumps({"theorems": rows}, indent=2) + "\n", SOURCES: source + "\n"})
        self.commit(f"record {branch}")

    def records(self):
        self.record("next", "base", "a", "b")
        self.git("branch", "-f", "work", "next")

    def stale(self):
        done, _ = self.join()
        self.assertEqual(done.returncode, 0, done.stderr)
        self.assertIn(STALE, done.stdout.strip().splitlines()[-1])
        self.assertIn("STALE RECORD", done.stdout.strip().splitlines()[-1])
        self.assertEqual((self.root / SOURCES).read_text(), "next\n")

    def test_the_digest_of_the_files_below_the_theorems_conflicts(self):
        self.records()
        self.record("next", "next", "a", "b")
        self.record("work", "work", "a", "b")
        self.stale()

    def test_two_fingerprints_of_one_theorem(self):
        self.records()
        self.record("next", "next", "a", "b", fingerprint=("a", "1"))
        self.record("work", "work", "a", "b", "c", fingerprint=("a", "2"))
        self.stale()
        rows = json.loads((self.root / RECORD).read_text())["theorems"]
        self.assertEqual({row["name"]: row["fingerprint"] for row in rows}, {"a": "1", "b": "0", "c": "0"})

    def test_a_fingerprint_and_a_statement_that_only_this_side_changed(self):
        self.records()
        self.record("next", "next", "a", "b", fingerprint=("a", "1"))
        self.record("work", "work", "a", "b", fingerprint=("a", "2"), statement=("b", ["mine"]))
        self.stale()
        rows = json.loads((self.root / RECORD).read_text())["theorems"]
        self.assertEqual([row["statement"] for row in rows], [["a"], ["mine"]])

    def test_two_changes_of_one_theorem(self):
        for field in ("statement", "axioms", "premises"):
            with self.subTest(field=field):
                self.setUp()
                self.records()
                self.record("next", "next", "a", "b", **{field: ("a", ["theirs"])})
                self.record("work", "work", "a", "b", **{field: ("a", ["ours"])})
                self.refused(f"{RECORD}: both sides changed a: {field}")

    def test_a_theorem_that_one_side_removed_and_the_other_changed(self):
        self.records()
        self.record("next", "next", "a")
        self.record("work", "work", "a", "b", statement=("b", ["mine"]))
        self.refused(f"{RECORD}: both sides changed b")

    def test_the_list_conflicts_without_the_digest(self):
        self.records()
        self.record("next", "base", "a", "b", fingerprint=("a", "1"))
        self.record("work", "base", "a", "b", fingerprint=("a", "2"))
        self.refused(f"these files conflict: {RECORD}")

    def test_another_file_beside_the_digest(self):
        self.records()
        for branch in ("next", "work"):
            self.record(branch, branch, "a", "b")
            self.change(branch, ("other.txt", "one", branch))
        self.refused("these files conflict: other.txt")

    def test_uncommitted_changes_and_nothing_to_join(self):
        done, _ = self.join()
        self.assertIn("already in this branch", done.stdout)
        self.write({"other.txt": "mine\n"})
        done = subprocess.run([sys.executable, "-B", ROOT / "scripts/join-next.py", "next"], cwd=self.root,
                              capture_output=True, text=True)
        self.assertIn("commit your changes first", done.stderr)
        self.assertEqual((self.root / "other.txt").read_text(), "mine\n")


if __name__ == "__main__":
    unittest.main()
