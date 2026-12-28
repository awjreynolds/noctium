import tempfile
import unittest
from pathlib import Path

from code_rules import lean as LEAN

ROOT = Path(__file__).resolve().parents[1]


class LeanRules(unittest.TestCase):
    def test_a_listed_function_names_every_form(self):
        path, before = "Noctium/IR/Effect.lean", "def other := match a with\n  | _ => none\n"
        named = before + "def Effect.writeTarget : Effect → Option String\n  | .write a | .put a => some a\n"
        good = named + "  | .read _ | .size (_ :: _) => none\n\n" + before.replace("other", "last")

        def texts(code):
            code = LEAN.blanked(code, list(LEAN.spans(code)))
            return [(hit.rule, hit.line, hit.text) for hit in LEAN.catch_all_hits(path, code)]

        self.assertEqual(texts(good), [])
        for pattern in (
            "_", "other", "(_)", "effect@_", ".read _ | _", "_other", "other'", "Other", "élse",
            "(_ : Effect)", "(_other : Effect)", "_ : Effect", "effect@(_)", "effect@same:_", "«else»",
        ):
            with self.subTest(pattern):
                hits = texts(named + f"  | {pattern} => none\n")
                self.assertEqual([(rule, line) for rule, line, _ in hits], [("silent-default", 5)])
        self.assertEqual(
            texts(before), [("silent-default", 1, "no definition of Effect.writeTarget")]
        )
        self.assertEqual(texts(named.replace("writeTarget", "writeTargets"))[0][1], 1)

    def test_a_returning_catch_all_fails_in_each_listed_function(self):
        for path, names in LEAN.COMPLETE_MATCHES.items():
            text = (ROOT / path).read_text()
            self.assertEqual(list(LEAN.catch_all_hits(path, text)), [])
            for name in names:
                with self.subTest(name), tempfile.TemporaryDirectory() as directory:
                    start = text.index(f"def {name}")
                    end = text.index("\n\n", start)
                    last = text.rindex("\n", 0, end)
                    broken = text[:last] + "\n    | _ => default" + text[last:]
                    target = Path(directory, path)
                    target.parent.mkdir(parents=True)
                    target.write_text(broken)
                    found = [hit for hit in LEAN.file_hits((Path(directory), path))
                             if hit.rule == "silent-default"]
                    self.assertEqual([hit.text for hit in found], [f"{name}: | _"])

    def test_the_opcode_rule_reads_every_part_of_impact(self):
        parts = sorted((ROOT / "Noctium/Backend/Impact").glob("*.lean"))
        self.assertTrue(any("def operandGroup" in part.read_text() for part in parts))
        for part in [ROOT / "Noctium/Backend/Impact.lean", *parts]:
            with self.subTest(part.name):
                path = part.relative_to(ROOT).as_posix()
                text = part.read_text() + "\ndef fields := [.native (0x90 + n)]\n"
                found = [hit.rule for hit in LEAN.lean_hits(path, text)]
                self.assertEqual(found.count("unchecked-opcode"), 1)
        self.assertFalse(LEAN.applies("unchecked-opcode", "Noctium/Backend/ImpactOther.lean"))

    def test_operand_arithmetic_uses_checked_groups(self):
        path = "Noctium/Backend/Impact/FieldGroups.lean"
        for code in range(0x30, 0xb0):
            for expr in (f"{code:#x} + n", f"n + {code:#X}", f"{code:#x}\n + keys.length"):
                text = f"def fields := [.native ({expr})]"
                self.assertEqual([h.rule for h in LEAN.lean_hits(path, text)], ["unchecked-opcode"])
        conditional = "[.native ((if pushPath then 0x70 else 0x50) + keys.length)]"
        self.assertEqual([h.rule for h in LEAN.lean_hits(path, conditional)], ["unchecked-opcode"])
        self.assertEqual(list(LEAN.lean_hits(path, "operandGroup 9 (keys.length + 1)")), [])
        self.assertEqual(list(LEAN.lean_hits(path, 'def note := "0x90 + n"')), [])
