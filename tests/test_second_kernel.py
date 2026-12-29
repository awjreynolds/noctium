import json
from pathlib import Path
import runpy
from tempfile import TemporaryDirectory
import unittest

ROOT = Path(__file__).resolve().parents[1]
CHECK = runpy.run_path(str(ROOT / "scripts/proofs/check-either-key-second-kernel.py"))
Export, inspect, controls, refused = (
    CHECK[name] for name in ("Export", "inspect", "controls", "refused"))
MISMATCH = "thread 'main' (7) panicked at src/tc.rs:955:71:\nassertion failed: self.def_eq(u, v)\n"


def small_export(circuit="circuit", kind="thm", axioms=CHECK["AXIOMS"]):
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
    with TemporaryDirectory() as directory:
        path = Path(directory) / "small.ndjson"
        path.write_text("".join(json.dumps(row, separators=(",", ":")) + "\n" for row in rows))
        return Export(path)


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
                         ("app", ("app", "EitherKeyRules.Rules", "EitherKey"),
                          "EitherKeyBytes.part0"))
        self.assertIn(CHECK["THEOREM"], found["the theorem is an axiom"].axioms)
        self.assertEqual(found["one more axiom"].axioms, [*CHECK["AXIOMS"], "added"])
        moved = found["one part holds the bytes before it"]
        self.assertEqual(moved.declaration("EitherKeyBytes.part30")[1]["value"],
                         export.declaration("EitherKeyBytes.part29")[1]["value"])
        inspect(moved)

    def test_only_the_named_stop_of_the_checker_is_a_refusal(self):
        mismatch, axiom = CHECK["MISMATCH"], CHECK["UNPERMITTED"].format("added")
        self.assertTrue(refused(101, MISMATCH, mismatch))
        self.assertTrue(refused(1, f"Error: {axiom}\n", axiom))
        for code, output, reason in (
                (0, "Checked 3 declarations with no errors\n", mismatch),
                ("memory", MISMATCH, mismatch), ("time", MISMATCH, mismatch),
                (-11, "", mismatch), (1, MISMATCH, mismatch),
                (101, MISMATCH.replace("tc.rs", "parser.rs"), mismatch),
                (1, 'export file declares unpermitted axiom "other"', axiom),
                (101, "Checked 3 declarations with no errors\n" + MISMATCH, mismatch)):
            with self.subTest(code=code, output=output):
                self.assertFalse(refused(code, output, reason))


if __name__ == "__main__":
    unittest.main()
