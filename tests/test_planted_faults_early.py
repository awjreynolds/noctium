import contextlib
import importlib
import io
import runpy
import sys
import time
import unittest
from pathlib import Path
from types import SimpleNamespace
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
location = importlib.import_module("lean_mutation_result").location
early = runpy.run_path(str(ROOT / "scripts/planted-faults-early.py"))
OLD = "/-- error: one -/\n#guard_msgs in\nfirst where\n\n#guard second\n"


def fault(file, content="same", check="#guard second"):
    return {"file": file, "test": "tests/T.lean", "check": check, "content": [file, content]}


def chosen(now, before, changed, new=OLD, old=OLD):
    found = early["choose"](now, before, set(changed), lambda name: new, lambda name: old)
    return [(choice.key, choice.level) for choice in found]


class Rule(unittest.TestCase):
    def test_a_change_elsewhere_chooses_nothing(self):
        faults = {"a": fault("A")}
        self.assertEqual(chosen(faults, faults, ["B", "tests/U.lean"]), [])

    def test_each_of_the_four_reasons_chooses_the_fault(self):
        faults = {"a": fault("A")}
        self.assertEqual(chosen(faults, faults, ["A"]), [("a", 3)])
        self.assertEqual(chosen(faults, faults, ["tests/T.lean"]), [("a", 2)])
        self.assertEqual(chosen(faults, faults, ["A", "tests/T.lean"]), [("a", 1)])
        self.assertEqual(chosen({"a": fault("A", "new")}, faults, []), [("a", 0)])

    def test_a_new_fault_is_chosen_and_a_new_number_is_not(self):
        self.assertEqual(chosen({"a": fault("A")}, {}, []), [("a", 0)])
        self.assertEqual(chosen({"a2": fault("A")}, {"a1": fault("A")}, []), [])

    def test_a_fault_that_moved_to_another_file_is_chosen(self):
        moved = fault("B") | {"content": fault("A")["content"]}
        self.assertEqual(chosen({"a": moved}, {"a": fault("A")}, []), [("a", 3)])

    def test_the_expected_message_of_its_own_check_goes_first(self):
        faults = {"a": fault("A"), "b": fault("A", check="#guard_msgs in first where")}
        new = OLD.replace("error: one", "error: two")
        self.assertEqual(chosen(faults, faults, ["tests/T.lean"], new), [("b", 0), ("a", 2)])

    def test_a_check_that_is_gone_or_there_twice_goes_first(self):
        faults = {"a": fault("A")}
        for new in ("#guard other\n", OLD + "\n#guard second\n"):
            with self.subTest(new=new):
                self.assertEqual(chosen(faults, faults, ["tests/T.lean"], new), [("a", 0)])

    def test_the_files_take_turns_within_a_level(self):
        faults = {"a1": fault("A"), "a2": fault("A"), "b1": fault("B")}
        self.assertEqual([key for key, _ in chosen(faults, faults, ["A", "B"])], ["a1", "b1", "a2"])

    def test_the_real_tables_are_read(self):
        faults = early["catalogue"](ROOT / "scripts")
        self.assertGreater(len(faults), 500)
        for key, row in faults.items():
            with self.subTest(key=key):
                self.assertTrue((ROOT / row["file"]).is_file() and (ROOT / row["test"]).is_file())
                self.assertGreater(location((ROOT / row["test"]).read_text(), row["check"]), 0)


def quiet(call, *arguments):
    output = io.StringIO()
    with contextlib.redirect_stdout(output), patch.dict("os.environ", GITHUB_ACTIONS="true"):
        return call(*arguments), output.getvalue()


class Run(unittest.TestCase):
    KEYS = ("a", "b", "c")

    def run_all(self, deadline, lost=()):
        def plant(command, **_):
            return SimpleNamespace(returncode=int(command[-1] in lost), stdout=f"{command[-1]} | row\n", stderr="")

        return quiet(early["run_all"], self.KEYS, "library", 5, deadline, plant)[0]

    def verdict(self, results):
        return quiet(early["verdict"], [early["Choice"](key, 0, "A") for key in self.KEYS], results)

    def test_a_fault_that_no_test_catches_is_red(self):
        results = self.run_all(time.monotonic() + 1000, lost="b")
        self.assertEqual(results, {"a": True, "b": False, "c": True})
        code, text = self.verdict(results)
        self.assertEqual(code, 1)
        self.assertIn("NOT CAUGHT: b\n", text)

    def test_caught_faults_are_green(self):
        code, text = self.verdict(self.run_all(time.monotonic() + 1000))
        self.assertEqual(code, 0)
        self.assertIn("3 of 3 chosen faults ran, 0 not caught", text)
        self.assertNotIn("::warning", text)

    def test_what_does_not_fit_is_named_in_one_line(self):
        code, text = self.verdict({"a": True, "b": None, "c": None})
        self.assertEqual(code, 0)
        self.assertRegex(text, r"(?m)^::warning .*planted-faults must run them: b c$")

    def test_no_fault_starts_after_the_time_and_an_empty_run_is_red(self):
        results = self.run_all(time.monotonic() + 1)
        self.assertEqual(results, dict.fromkeys(self.KEYS))
        self.assertEqual(self.verdict(results)[0], 1)


if __name__ == "__main__":
    unittest.main()
