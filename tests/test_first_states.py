from pathlib import Path
import runpy
import sys
from tempfile import TemporaryDirectory
import unittest

EVERY_PULL_REQUEST = True
ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
CHECK = runpy.run_path(str(ROOT / "scripts/check-first-states.py"))
constructed, problems, disagreements = (
    CHECK[name] for name in ("constructed", "problems", "disagreements"))
FOUND = {"examples/One.lean": ["One"], "examples/Two.lean": ["Space.Two"]}
STATED = {"One": ("One.first", "proofs/One.lean")}
WITHOUT = {"Space.Two": "a reason"}


class Names(unittest.TestCase):
    def test_every_example_stands_in_the_list(self):
        found = CHECK["examples"](ROOT)
        self.assertEqual(list(problems(found, CHECK["STATED"], CHECK["WITHOUT"])), [])

    def test_the_list_of_reasons_only_shrinks(self):
        self.assertLessEqual(len(CHECK["WITHOUT"]), 10)

    def test_a_new_example_is_refused(self):
        with TemporaryDirectory() as folder:
            path = Path(folder) / "examples/New/Contract.lean"
            path.parent.mkdir(parents=True)
            path.write_text("noctium_contract Fresh where\n  cell a : Native\n"
                            "  constructor(x : Native) where\n    initialize a := x\n  end\nend\n")
            found = CHECK["examples"](Path(folder))
        self.assertEqual(found, {"examples/New/Contract.lean": ["Fresh"]})
        [reason, *_] = problems(found, {}, {})
        self.assertRegex(reason, "^Fresh: no theorem states what its constructor stores")

    def test_a_declaration_that_the_check_cannot_read_is_refused(self):
        self.assertEqual(list(CHECK["unread"](ROOT)), [])
        plain = ("noctium_contract Seen where\n  cell a : Native\n"
                 "  constructor(x : Native) where\n    initialize a := x\n  end\nend\n")
        helper = plain.replace("(x : Native) where\n    initialize a := x\n  end", ' from setup entry "start"')
        proof = "\ntheorem both : True ∧ True := by\n  constructor <;> trivial\n"
        for text, reason in (
                (helper.replace("  constructor", "  /- a -/ constructor"), "writes constructor 1 times"),
                (plain.replace("noctium", "/- An example. -/ noctium"), "writes noctium_contract 1 times"),
                (plain + plain.replace("noctium", " noctium"), "writes noctium_contract 2 times"),
                (plain.replace("  constructor", "  /- a -/ constructor"), "writes constructor 1 times")):
            with self.subTest(reason=reason), TemporaryDirectory() as folder:
                path = Path(folder) / "examples/New.lean"
                path.parent.mkdir()
                for good in (plain, helper, plain + proof):
                    path.write_text(good)
                    self.assertEqual(list(CHECK["unread"](Path(folder))), [])
                    self.assertEqual(CHECK["examples"](Path(folder)), {"examples/New.lean": ["Seen"]})
                path.write_text(text)
                [found] = CHECK["unread"](Path(folder))
                self.assertRegex(found, f"^examples/New.lean: it {reason} and this check reads")

    def test_each_wrong_list_is_refused(self):
        self.assertEqual(list(problems(FOUND, STATED, WITHOUT)), [])
        for stated, without, reason in (
                ({}, WITHOUT, "One: no theorem states"),
                (STATED, {}, "Space.Two: no theorem states"),
                (STATED, WITHOUT | {"One": "a reason"}, "One: in STATED and in WITHOUT"),
                (STATED, WITHOUT | {"Gone": "a reason"}, "Gone: no example with a constructor")):
            with self.subTest(reason=reason):
                [found] = problems(FOUND, stated, without)
                self.assertIn(reason, found)
        twice = FOUND | {"examples/Copy.lean": ["One"]}
        self.assertEqual(list(problems(twice, STATED, WITHOUT)), ["One: two examples have this name"])

    def test_reads_names_in_their_namespace(self):
        text = ("namespace A.B\nnoctium_contract «Odd» where\n  constructor() where\n  end\nend\n"
                "end A.B\nnoctium_contract None where\n  entry x uses y where\n  end\nend\n"
                "noctium_contract Last where\n  constructor() where initialize a := 0 end\nend\n")
        self.assertEqual(constructed(text), ["A.B.Odd", "Last"])

    def test_the_page_names_the_examples_without_a_proof(self):
        for name in ("Ballot", "CheckIn", "DoubleBooking", "Escrow", "SharedPrice"):
            self.assertEqual(CHECK["WITHOUT"][name], CHECK["NO_PROOF"])
            self.assertIn(name, (ROOT / "docs/guide/proof.md").read_text())

    def test_a_project_is_read_apart_from_the_rest(self):
        found = {"examples/P/Contract.lean": ["P"], "examples/Q/Contract.lean": ["Q"]}
        stated = {"P": ("P.first", "examples/P/Proof.lean"), "Q": ("Q.first", "proofs/Q.lean")}
        self.assertEqual(CHECK["groups"](found, stated), {
            ".": ["examples/Q/Contract.lean", "proofs/Q.lean"],
            "examples/P": ["Contract.lean", "Proof.lean"]})


class Answers(unittest.TestCase):
    def test_each_disagreement_with_lean_is_named(self):
        good = {"constructed": ["One", "Space.Two"], "claims": {"One": None}}
        self.assertEqual(list(disagreements(FOUND, good, STATED)), [])
        for change, reason in (
                ({"constructed": ["One"]}, "Space.Two: Lean finds no constructor"),
                ({"constructed": ["One", "Space.Two", "Hidden"]}, "Hidden: Lean finds a constructor"),
                ({"claims": {"One": "it is no theorem"}}, "One: it is no theorem"),
                ({"claims": {}}, "One: Lean was not asked")):
            with self.subTest(reason=reason):
                [found] = disagreements(FOUND, good | change, STATED)
                self.assertIn(reason, found)


if __name__ == "__main__":
    unittest.main()
