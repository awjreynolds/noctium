import json
import os
from pathlib import Path
import runpy
import sys
from tempfile import TemporaryDirectory
import time
import types
import unittest
from unittest import mock

ROOT = Path(__file__).resolve().parents[1]
CHECK = runpy.run_path(str(ROOT / "scripts/proofs/check-either-key-second-kernel.py"))
Export, inspect, controls, refused, bounded, accepted = (CHECK[name] for name in (
    "Export", "inspect", "controls", "refused", "bounded", "accepted"))
MISMATCH = (
    "\nthread 'main' (185586348) panicked at src/tc.rs:955:71:\n"
    "assertion failed: self.def_eq(u, v)\n"
    "note: run with `RUST_BACKTRACE=1` environment variable to display a backtrace\n")
UNPERMITTED = ('Error: export file declares unpermitted axiom "added"\n\n'
               "run with `-h` or `--help` for help\n")


class Clock:
    """A clock on which one pause takes longer than every limit."""

    def __init__(self):
        self.now = 0

    def monotonic(self):
        return self.now

    def sleep(self, _):
        time.sleep(0.5)
        self.now += 1000


def small_rows(circuit="circuit", kind="thm", axioms=CHECK["AXIOMS"]):
    rows, names, constants = [{"meta": {}}], {"": 0}, {}

    def name(text):
        if text not in names:
            before, _, last = text.rpartition(".")
            pre = name(before)
            names[text] = len(names)
            rows.append({"in": names[text], "str": {"pre": pre, "str": last}})
        return names[text]

    def constant(text):
        index = name(text)
        if text not in constants:
            constants[text] = len(rows) + 100
            rows.append({"const": {"name": index, "us": []}, "ie": constants[text]})
        return constants[text]

    def apply(function, argument):
        rows.append({"app": {"arg": argument, "fn": function}, "ie": len(rows) + 100})
        return rows[-1]["ie"]

    bytes_ = constant("Bytes")
    for axiom in axioms:
        rows.append({"axiom": {"isUnsafe": False, "levelParams": [], "name": name(axiom),
                               "type": bytes_}})
    for part in ("part0", "part29", "part30", "circuit"):
        value = constant(f"value.{part}")
        rows.append({"def": {"levelParams": [], "name": name(f"EitherKeyBytes.{part}"),
                             "type": bytes_, "value": value}})
        constant(f"EitherKeyBytes.{part}")
    rules = apply(constant("EitherKeyRules.Rules"), constant("EitherKey"))
    rows.append({kind: {"levelParams": [], "name": name("EitherKeyProof.rules"),
                        "type": apply(rules, constant(f"EitherKeyBytes.{circuit}")),
                        "value": bytes_}})
    return rows


def write(directory, rows):
    path = Path(directory) / "small.ndjson"
    path.write_text("".join(json.dumps(row, separators=(",", ":")) + "\n" for row in rows))
    return path


def export_of(rows):
    with TemporaryDirectory() as directory:
        return Export(write(directory, rows))


def small_export(**changed):
    return export_of(small_rows(**changed))


class SecondKernel(unittest.TestCase):
    def test_the_expected_statement_and_axioms_pass(self):
        inspect(small_export())

    def test_another_statement_an_axiom_or_a_missing_one_is_refused(self):
        for changed, reason in (
                ({"circuit": "part0"}, "wrong statement"),
                ({"kind": "axiom"}, "no closed theorem"),
                ({"axioms": ("propext", "Quot.sound")}, "unexpected axioms"),
                ({"axioms": (*CHECK["AXIOMS"], "sorryAx")}, "unexpected axioms")):
            with self.subTest(changed=changed), self.assertRaisesRegex(ValueError, reason):
                inspect(small_export(**changed))

    def test_each_control_changes_what_it_names(self):
        export = small_export()
        found = {}
        for title, _, lines in controls(export):
            with TemporaryDirectory() as directory:
                path = Path(directory) / "changed.ndjson"
                path.write_text("\n".join(lines) + "\n")
                found[title] = Export(path)
        moved = found["the statement names other bytes"]
        self.assertEqual(moved.expression(moved.declaration(CHECK["THEOREM"])[1]["type"]),
                         ("app", CHECK["STATEMENT"][1], ("const", ("EitherKeyBytes", "part0"))))
        self.assertIn(("EitherKeyProof", "rules"), found["the theorem is an axiom"].axioms)
        self.assertEqual(found["one more axiom"].axioms, [*export.axioms, ("added",)])
        moved = found["one part holds the bytes before it"]
        self.assertEqual(moved.declaration("EitherKeyBytes.part30")[1]["value"],
                         export.declaration("EitherKeyBytes.part29")[1]["value"])
        inspect(moved)

    def test_a_theorem_without_a_proof_is_refused(self):
        rows = small_rows()
        del rows[-1]["thm"]["value"]
        with self.assertRaisesRegex(ValueError, "with a proof"):
            inspect(export_of(rows))

    def test_one_component_with_a_dot_is_another_name(self):
        rows = small_rows()
        for row in rows:
            if "in" in row and row["str"]["str"] == "circuit":
                row["str"] = {"pre": 0, "str": "EitherKeyBytes.circuit"}
        replayed = mock.Mock(side_effect=AssertionError("replayed"))
        with (TemporaryDirectory() as directory,
              mock.patch.dict(accepted.__globals__, replay=replayed),
              self.assertRaisesRegex(ValueError, "wrong statement")):
            accepted("nanoda", Path(directory), write(directory, rows))
        replayed.assert_not_called()

    def test_a_number_in_a_name_is_no_text(self):
        rows = small_rows()
        for row in rows:
            if "in" in row and row["str"]["str"] == "propext":
                row["num"] = {"pre": row.pop("str")["pre"], "i": 7}
        with self.assertRaisesRegex(ValueError, "unexpected axioms"):
            inspect(export_of(rows))

    def test_only_the_whole_message_of_the_checker_is_a_refusal(self):
        mismatch, axiom = CHECK["MISMATCH"], CHECK["unpermitted"]("added")
        self.assertTrue(refused(101, MISMATCH, mismatch))
        self.assertTrue(refused(1, UNPERMITTED, axiom))
        for code, output, reason in (
                (0, "Checked 3 declarations with no errors\n", mismatch),
                ("memory", MISMATCH, mismatch), ("time", MISMATCH, mismatch),
                ("unmeasured", UNPERMITTED, axiom), (-11, "", mismatch),
                (1, MISMATCH, mismatch), (101, UNPERMITTED, axiom),
                (101, MISMATCH.replace("tc.rs", "parser.rs"), mismatch),
                (101, MISMATCH.replace("955", "956"), mismatch),
                (101, MISMATCH.replace("(u, v)", "(u, v) && self.other()"), mismatch),
                (101, "Error: broken export\n" + MISMATCH, mismatch),
                (1, UNPERMITTED.replace("added", "other"), axiom),
                (1, UNPERMITTED.replace("export file", "parser failed on string: export file"),
                 axiom),
                (1, UNPERMITTED + "Error: broken export\n", axiom),
                (101, "Checked 3 declarations with no errors\n" + MISMATCH, mismatch)):
            with self.subTest(code=code, output=output):
                self.assertFalse(refused(code, output, reason))


class Limits(unittest.TestCase):
    def run_child(self, source, **changed):
        with mock.patch.dict(bounded.__globals__, changed):
            return bounded([sys.executable, "-c", source])

    def exit_peak(self, peak):
        def wait(process, options):
            found, status, usage = os.wait4(process, options)
            return found, status, types.SimpleNamespace(ru_maxrss=peak if found else 0)
        replaced = types.SimpleNamespace(**vars(os) | {"wait4": wait})
        return {"os": replaced}

    def test_a_run_within_the_limits_keeps_its_code_and_its_peak(self):
        for code in (0, 101):
            found, output, _, peak = self.run_child(f"import sys; print('x'); sys.exit({code})")
            self.assertEqual((found, output), (code, "x\n"))
            self.assertGreater(peak, 10**6)
            self.assertLess(peak, 10**9)

    def test_the_peak_has_the_unit_of_the_system(self):
        for system, peak in (("darwin", 5000), ("linux", 5000 * 1024)):
            with mock.patch.object(sys, "platform", system):
                self.assertEqual(self.run_child("", **self.exit_peak(5000))[3], peak)

    def test_an_exit_after_the_deadline_is_no_result(self):
        for code in (0, 101):
            source = f"import sys, time; time.sleep(0.2); sys.exit({code})"
            self.assertEqual(self.run_child(source, time=Clock())[0], "time")

    def test_a_run_that_does_not_end_is_stopped(self):
        source = "import time; time.sleep(60)"
        for limit, reason in (({"SECONDS": 0.2}, "time"), ({"MEMORY": 1000}, "memory")):
            stopped, _, seconds, _ = self.run_child(source, **limit)
            self.assertEqual(stopped, reason)
            self.assertLess(seconds, 20)

    def test_a_run_without_a_measurement_is_no_result(self):
        source = "import time; time.sleep(60)"
        self.assertEqual(self.run_child(source, resident=lambda _: None)[0], "unmeasured")
        self.assertEqual(self.run_child("", **self.exit_peak(0))[0], "unmeasured")

    def test_a_peak_that_no_live_reading_saw_is_no_result(self):
        found = self.run_child("", resident=lambda _: 1, **self.exit_peak(17 * 1000**3))
        self.assertEqual(found[0], "memory")


if __name__ == "__main__":
    unittest.main()
