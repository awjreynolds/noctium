"""Run with python3 tests/compiler-core/test_forms.py."""

from pathlib import Path
import re
import runpy
import unittest

ROOT = Path(__file__).resolve().parents[2]
script = runpy.run_path(str(ROOT / "scripts/compare-forms.py"))
FORMS = script["grammar"](path.read_text() for path in sorted((ROOT / "Noctium").rglob("*.lean")))


class Forms(unittest.TestCase):
    def test_grammar(self):
        source = (
            'scoped syntax "one(" nlexpr ")" : nlexpr\n'
            'scoped syntax:50 (name := two) nlexpr:51 "=="\n  nlexpr:51 : nlexpr\n'
            'scoped syntax "three(" "[" nlexpr,* "]" ")" : nlexpr\n'
            'scoped syntax "other" nlexpr : nlcstmt\n'
        )
        self.assertEqual(
            list(script["grammar"]([source])),
            ["<nlexpr> == <nlexpr>", "one( <nlexpr> )", "three( [ <nlexpr*> ] )"],
        )

    def test_repeated_form(self):
        source = 'scoped syntax "one(" nlexpr ")" : nlexpr\n'
        with self.assertRaisesRegex(SystemExit, "two forms read as one"):
            script["grammar"]([source, source])

    def test_every_form_is_read(self):
        coverage = (ROOT / "tests/SyntaxFormCoverage.lean").read_text()
        listed = coverage.split("def expressionForms", 1)[1].split("def effectForms", 1)[0]
        self.assertEqual(len(re.findall(r'"[^"]+"', listed)), len(FORMS))

    def test_every_hole_changes(self):
        for name, parts in FORMS.items():
            for frontend in script["FRONTENDS"]:
                cases = script["assignments"](parts, frontend)
                for index in range(sum(hole is not None for hole, _ in parts)):
                    with self.subTest(name=name, frontend=frontend, index=index):
                        self.assertGreater(len({case[index] for case in cases}), 1)

    def test_right_operands_change_one_at_a_time(self):
        name = "secp256k1EcdsaVerify( <nlexpr> , <nlexpr> , <nlexpr> , <nlexpr> )"
        cases = script["assignments"](FORMS[name], "core")
        right = ("digest", "ks", "ks", "kp")
        self.assertIn(right, cases)
        for index in range(4):
            self.assertIn((*right[:index], "small", *right[index + 1:]), cases)

    def test_differences(self):
        before = {"a": [1], "b": [2], "c": [3]}
        after = {"b": [2], "c": [4], "d": [5]}
        found = script["differences"](before, after)
        self.assertEqual([line.splitlines()[0] for line in found], ["missing a", "changed c", "extra d"])
        self.assertEqual(script["differences"](before, before), [])

    def test_wrongly_refused(self):
        check = script["wrongly_refused"]
        self.assertEqual(check({"core add( <nlexpr> , <nlexpr> )": [9, 1, ""]}), [])
        self.assertEqual(len(check({"core add( <nlexpr> , <nlexpr> )": [9, 0, ""]})), 1)
        self.assertEqual(len(check({"core left( Payload <ident> , <nlexpr> )": [9, 1, ""]})), 1)


if __name__ == "__main__":
    unittest.main()
