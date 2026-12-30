import contextlib
import copy
import importlib
import io
import json
import os
import runpy
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path
from unittest.mock import Mock, patch

ROOT = Path(__file__).resolve().parents[1]
SCRIPT = ROOT / "scripts/lean-mutations.py"
sys.path.insert(0, str(SCRIPT.parent))
split = importlib.import_module("lean_mutation_parts")
catalog = runpy.run_path(str(SCRIPT))
faults = catalog["faults"]
suite_for = catalog["suites"] | catalog["frontend_suites"]
silent = catalog["silent"]


def answers(keys):
    return {key: {"result": split.NO_EFFECT if key in silent else split.CAUGHT,
                  "answer": f"{key} | row"} for key in keys}


class Division(unittest.TestCase):
    def test_every_fault_is_in_one_part_for_every_number_of_machines(self):
        for count in (*range(1, 41), len(faults)):
            with self.subTest(count=count):
                parts = split.divide(list(faults), count)
                self.assertEqual(len(parts), count)
                self.assertCountEqual([key for part in parts for key in part], faults)
                self.assertLessEqual(max(map(len, parts)) - min(map(len, parts)), 1)

    def test_the_faults_are_dealt_in_turn(self):
        self.assertEqual(split.divide(list("abcdefg"), 3), [["a", "d", "g"], ["b", "e"], ["c", "f"]])

    def test_what_is_no_division_is_refused(self):
        for text in ("", "1", "0/2", "3/2", "1/0", "01/2", "1/2/3", "-1/2", "1/2 ", "a/b"):
            with self.subTest(text=text), self.assertRaisesRegex(split.Refused, "is not I/N"):
                split.parse_part(text)
        with self.assertRaisesRegex(split.Refused, "selected twice"):
            split.divide(["a", "a"], 1)
        with self.assertRaisesRegex(split.Refused, "2 parts for 1 faults"):
            split.divide(["a"], 2)


class Names(unittest.TestCase):
    def test_a_second_fault_with_a_name_is_refused_however_it_is_declared(self):
        cases = importlib.import_module("helper_mutations").CASES
        helper = cases[-1]
        ways = {
            "field1": lambda: catalog["group"]("field", "Field", [("a", "b")]),
            "frontState1": lambda: catalog["frontend_group"]("frontState", "Authoring", "Frontend", [("a", "b")]),
            "frontCoreMsg1": lambda: catalog["frontend_messages"]("frontCoreMsg", "Authoring", [("Frontend", "a")]),
            helper[0]: lambda: runpy.run_path(str(SCRIPT)),
        }
        before = dict(faults), dict(suite_for)
        with patch.object(sys.modules["helper_mutations"], "CASES", [*cases, helper]):
            for name, declare in ways.items():
                with self.subTest(name=name), self.assertRaisesRegex(
                        ValueError, f"^two planted faults have the name {name}$"):
                    declare()
        self.assertEqual((dict(faults), catalog["suites"] | catalog["frontend_suites"]), before)


class Joining(unittest.TestCase):
    def setUp(self):
        self.names = ["privacy", "field"]
        self.selected = catalog["selection"](self.names)
        self.parts = split.divide(self.selected, 3)
        self.sources = split.subject()
        scratch = tempfile.TemporaryDirectory()
        self.addCleanup(scratch.cleanup)
        self.folder = Path(scratch.name)
        self.records = [
            {"part": number, "of": 3, "names": self.names, "subject": self.sources, "faults": answers(part),
             "suites": sorted({suite_for[key] for key in part}), "finished": True}
            for number, part in enumerate(self.parts, 1)]

    def join(self, records):
        for path in self.folder.iterdir():
            path.unlink()
        for number, record in enumerate(records):
            (self.folder / f"{number}.json").write_text(json.dumps(record))
        return self.join_folder()

    def join_folder(self):
        output = io.StringIO()
        code = 0
        with contextlib.redirect_stdout(output), patch.object(split, "subject", return_value=self.sources):
            try:
                catalog["join"](self.folder, 3, self.names, self.selected)
            except SystemExit as error:
                code = 1
                output.write(str(error.code))
        return code, output.getvalue()

    def refused(self, records, *texts):
        code, output = self.join(records)
        self.assertEqual(code, 1, output)
        self.assertIn("The parts are not one run", output)
        for text in texts:
            self.assertIn(text, output)

    def test_all_parts_give_every_row_in_the_order_of_one_run(self):
        code, output = self.join(self.records[::-1])
        self.assertEqual(code, 0, output)
        self.assertEqual(output.splitlines(), [
            catalog["HEADER"], *(f"{key} | row" for key in self.selected), f"{len(self.selected)} faults in 3 parts, 0 not caught"])

    def test_every_fault_that_was_not_caught_is_named(self):
        for key in self.selected:
            records = copy.deepcopy(self.records)
            for record in records:
                if key in record["faults"]:
                    record["faults"][key]["result"] = split.MISSED
            with self.subTest(key=key):
                code, output = self.join(records)
                self.assertEqual((code, output.splitlines()[-1]), (1, f"Uncaught or invalid: {key}"))

    def test_a_missing_or_repeated_part_is_refused(self):
        for number, part in enumerate(self.parts, 1):
            rest = [record for record in self.records if record["part"] != number]
            with self.subTest(number=number):
                self.refused(rest, f"part {number} is missing. Not run: {' '.join(part)}")
                self.refused([*self.records, self.records[number - 1]], f"part {number} is there twice")
        self.refused([], *(f"part {number} is missing" for number in (1, 2, 3)))

    def test_a_missed_fault_is_named_also_when_a_part_is_missing(self):
        records = copy.deepcopy(self.records[:2])
        key = self.parts[0][0]
        records[0]["faults"][key]["result"] = split.MISSED
        self.refused(records, "part 3 is missing", f"so far: {key}")

    def test_every_lost_repeated_or_changed_entry_is_refused(self):
        for index, record in enumerate(self.records):
            others = [key for key in self.selected if key not in record["faults"]]
            for key in record["faults"]:
                changed = copy.deepcopy(self.records)
                del changed[index]["faults"][key]
                with self.subTest(lost=key):
                    self.refused(changed, f"part {index + 1} did not run: {key}")
                for field, values in (("result", ["", "skipped", "cancelled", None, split.NO_EFFECT]),
                                      ("answer", ["", "other1 | row", f"{key}0 | row", None])):
                    for value in values:
                        changed = copy.deepcopy(self.records)
                        changed[index]["faults"][key][field] = value
                        with self.subTest(key=key, field=field, value=value):
                            self.refused(changed)
            for key in others:
                changed = copy.deepcopy(self.records)
                changed[index]["faults"] |= answers([key])
                with self.subTest(twice=key):
                    self.refused(changed, f"part {index + 1} ran faults of another part: {key}")

    def test_every_field_of_a_record_counts(self):
        wrong = {"part": [0, 4, "1", None, True], "of": [1, 2, 4, "3", None], "names": [[], ["privacy"], None],
                 "subject": ["", "0" * 64, None], "faults": [{}, [], None], "suites": [{}, {"Field": 1}, [], ["Field", "Field"], [1], None],
                 "finished": [False, None, 1, "true"]}
        self.assertEqual(wrong.keys(), split.FIELDS)
        for index in range(3):
            for field, values in wrong.items():
                without = copy.deepcopy(self.records)
                del without[index][field]
                with self.subTest(index=index, without=field):
                    self.refused(without)
                for value in values:
                    changed = copy.deepcopy(self.records)
                    changed[index][field] = value
                    with self.subTest(index=index, field=field, value=value):
                        self.refused(changed)
            for suite in self.records[index]["suites"]:
                changed = copy.deepcopy(self.records)
                changed[index]["suites"].remove(suite)
                with self.subTest(index=index, suite=suite):
                    self.refused(changed, "did not run its suites without a fault")
        self.refused([*self.records[:2], self.records[2] | {"skipped": True}], "is no record")

    def test_what_is_no_record_is_refused(self):
        for name, text in (("log.txt", "done"), ("empty.json", ""), ("list.json", "[]"), ("half.json", '{"part": 1')):
            self.join(self.records)
            (self.folder / name).write_text(text)
            with self.subTest(name=name):
                code, output = self.join_folder()
                self.assertEqual(code, 1)
                self.assertIn(f"{name} is no record", output)

    def test_a_fault_without_effect_is_not_called_caught(self):
        key, = silent
        row = {"result": split.CAUGHT, "answer": f"{key} | row"}
        record = self.records[0] | {"faults": {key: row}, "suites": [suite_for[key]]}
        for result, count in ((split.CAUGHT, 1), (split.NO_EFFECT, 0), (split.MISSED, 0)):
            row["result"] = result
            with self.subTest(result=result):
                found = split.record_problems(record, [key], self.names, silent, suite_for, self.sources)
                self.assertEqual(len(found), count, found)

class Library(unittest.TestCase):
    def test_every_file_that_decides_an_answer_changes_the_subject_of_a_part(self):
        names = ("lean-toolchain", "Noctium/Row.lean", "contracts/Row.lean", "tests/deep/Row.lean", "proofs/Row.lean",
                 "scripts/lean-mutations.tsv", "scripts/helper_mutations.py", "scripts/lean_answer.py")
        with tempfile.TemporaryDirectory() as directory, contextlib.chdir(directory):
            for name in names:
                Path(name).parent.mkdir(parents=True, exist_ok=True)
                Path(name).write_text("first")
            before = split.subject()
            for name in names:
                Path(name).write_text("second")
                with self.subTest(name=name):
                    self.assertNotEqual(split.subject(), before)
                Path(name).write_text("first")
            self.assertEqual(split.subject(), before)

    def test_a_library_of_other_sources_or_with_a_changed_module_is_refused(self):
        module = Path("Noctium/Row")
        with tempfile.TemporaryDirectory() as directory, contextlib.chdir(directory):
            base = Path("base")
            for path in (Path("lean-toolchain"), Path("Noctium/Row.lean"), Path("contracts/Row.lean"),
                         Path("tests/Row.lean"), base / "Noctium/Row.olean"):
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_text("first")
            with self.assertRaisesRegex(split.Refused, "not made by --prepare"):
                split.check_library(base, [module])
            split.write_library(base)
            split.check_library(base, [module])
            with self.assertRaisesRegex(split.Refused, "lacks Noctium/Lost"):
                split.check_library(base, [module, Path("Noctium/Lost")])
            Path("tests/Row.lean").write_text("a test decides no module")
            split.check_library(base, [module])
            for path in (Path("lean-toolchain"), Path("Noctium/Row.lean"), Path("contracts/Row.lean"), base / "Noctium/Row.olean"):
                path.write_text("second")
                with self.subTest(path=path), self.assertRaisesRegex(split.Refused, "other sources|was changed"):
                    split.check_library(base, [module])
                path.write_text("first")
            added = base / "Noctium/More.olean"
            added.write_text("more")
            with self.assertRaisesRegex(split.Refused, "was changed"):
                split.check_library(base, [module])
            added.unlink()
            with patch.object(split, "machine", return_value="Other"), self.assertRaisesRegex(split.Refused, "another kind"):
                split.check_library(base, [module])
            split.check_library(base, [module])


class Running(unittest.TestCase):
    """The real run with a compiler that answers at once: one run and joined parts must say the same."""

    def run_part(self, folder, name, selected, number, count, missed=(), stop=None):
        def compiler(*args, **_):
            Path(args[args.index("-o") + 1]).write_text("rebuilt")
            return subprocess.CompletedProcess([], 0, "", "")

        def check(test, *_, expected=None, **__):
            if expected is None:
                return "pass"
            key = next(key for key in selected if catalog["checks"][key] is expected)
            if key == stop:
                raise KeyboardInterrupt("the machine stopped")
            if key in missed:
                return "pass"
            return f"caught by {test}"

        run = catalog["run"]
        base = folder / "base"
        base.mkdir(exist_ok=True)
        record = split.Record(folder / f"{name}.json", number, count, [])
        with patch.dict(os.environ), patch.dict(run.__globals__, lean=compiler, check=check, build_dependencies=Mock()), \
                patch.dict(catalog["OVERLAY"]["rebuild"].__globals__, JOBS=1):
            run(base, selected, folder, None, record)

    def test_joined_parts_print_the_rows_of_one_run(self):
        selected = catalog["selection"](["field", "arithmetic"])
        missed = {selected[1], selected[-1]}
        plan = split.divide(selected, 3)
        with tempfile.TemporaryDirectory() as directory:
            folder = Path(directory)
            once = io.StringIO()
            with contextlib.redirect_stdout(once), self.assertRaisesRegex(SystemExit, " ".join(sorted(missed, key=selected.index))):
                self.run_part(folder, "once", selected, 1, 1, missed)
            records = folder / "records"
            records.mkdir()
            for number, part in enumerate(plan, 1):
                with contextlib.redirect_stdout(io.StringIO()), contextlib.suppress(SystemExit):
                    self.run_part(folder, str(number), part, number, 3, missed)
                (folder / f"{number}.json").rename(records / f"{number}.json")
            joined = io.StringIO()
            with contextlib.redirect_stdout(joined), self.assertRaisesRegex(
                    SystemExit, f"^Uncaught or invalid: {' '.join(sorted(missed, key=selected.index))}$"):
                catalog["join"](records, 3, [], selected)
            rows = [line for line in once.getvalue().splitlines() if not line.startswith(("control ", "restored "))]
            self.assertEqual(joined.getvalue().splitlines()[:-1], rows)

    def test_a_part_that_is_stopped_leaves_an_unfinished_record(self):
        selected = catalog["selection"](["field"])
        with tempfile.TemporaryDirectory() as directory:
            folder = Path(directory)
            with contextlib.redirect_stdout(io.StringIO()), self.assertRaisesRegex(KeyboardInterrupt, "the machine stopped"):
                self.run_part(folder, "part", selected, 1, 1, stop=selected[3])
            record = split.read_record(folder / "part.json")
            self.assertEqual([*record["faults"]], selected[:3])
            found = split.record_problems(record, selected, [], silent, suite_for, split.subject())
            self.assertEqual(found, ["part 1 stopped before its end", f"part 1 did not run: {' '.join(selected[3:])}"])
            with self.assertRaisesRegex(split.Refused, "exists already"):
                split.Record(folder / "part.json", 1, 1, [])


class Command(unittest.TestCase):
    def command(self, *args, cwd=ROOT):
        return subprocess.run([sys.executable, "-B", SCRIPT, *map(str, args)], cwd=cwd, capture_output=True, text=True)

    def test_a_fault_without_its_place_stops_every_part_and_the_join(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            for name in ("Noctium", "tests", "contracts", "proofs"):
                (root / name).mkdir()
            for item in Path(ROOT, "Noctium").iterdir():
                if item.name != "Field.lean":
                    (root / "Noctium" / item.name).symlink_to(item)
            (root / "Noctium/Field.lean").write_text("")
            for way in (["--part", "1/2", "--lib", "lib", "--record", "1.json"], ["--part", "2/2", "--lib", "lib", "--record", "2.json"],
                        ["--join", "2", "records"], ["--prepare", "new"]):
                with self.subTest(way=way):
                    result = self.command(*way, cwd=root)
                    self.assertEqual(result.returncode, 2, result.stderr)
                    self.assertIn("field1: Field: missing mutation target", result.stderr)
                    self.assertFalse([*root.glob("*.json"), *root.glob("new")])

    def test_ways_that_exclude_each_other_are_refused(self):
        for args in (["--part", "1/2"], ["--part", "1/2", "--lib", "x"], ["--record", "x"],
                     ["--join", "2", "x", "--part", "1/2"], ["--prepare", "x", "--original", "tests"], ["nothing1"]):
            with self.subTest(args=args):
                self.assertEqual(self.command(*args).returncode, 2)

    def test_a_part_needs_a_prepared_library(self):
        with tempfile.TemporaryDirectory() as directory:
            record = Path(directory, "1.json")
            result = self.command("--part", "1/2", "--lib", directory, "--record", record, "field")
            self.assertEqual(result.returncode, 1)
            self.assertIn("was not made by --prepare", result.stderr)
            self.assertFalse(record.exists())


if __name__ == "__main__":
    unittest.main()
