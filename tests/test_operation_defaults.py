import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))

from code_rules.lean import COMPLETE_MATCHES, blanked, catch_all_hits, spans


class OperationDefaults(unittest.TestCase):
    def test_production_matches(self):
        for path in COMPLETE_MATCHES:
            with self.subTest(path=path):
                source = (ROOT / path).read_text()
                code = blanked(source, list(spans(source)))
                self.assertEqual(list(catch_all_hits(path, code)), [])

    def test_each_guarded_refusal_requires_an_effect(self):
        path = "Noctium/Backend/Impact/GuardedEffects.lean"
        source = (ROOT / path).read_text()
        code = blanked(source, list(spans(source)))
        lines = code.splitlines(keepends=True)
        refusal = "| some _, .requireAbsent .. =>"
        arms = [index for index, line in enumerate(lines) if refusal in line]
        self.assertEqual(len(arms), 2)
        for index in arms:
            for pattern in ("_", "ignored", "(ignored : Effect)"):
                with self.subTest(line=index + 1, pattern=pattern):
                    changed = lines.copy()
                    changed[index] = changed[index].replace(".requireAbsent ..", pattern)
                    hits = list(catch_all_hits(path, "".join(changed)))
                    self.assertEqual([(hit.rule, hit.line) for hit in hits],
                                     [("silent-default", index + 1)])

    def test_each_match_requires_a_decision(self):
        for path, names in COMPLETE_MATCHES.items():
            for name in names:
                for default in ("_", "unknown", "(ignored : Effect)"):
                    with self.subTest(name=name, default=default):
                        guarded = name == "appendEffectWithActivity"
                        subject = "activity, effect" if guarded else "effect"
                        prefix = "some _, " if guarded else ""
                        code = "".join(
                            f"def {other} := match {subject} with\n  | {prefix}.checkpoint => none\n"
                            + (f"  | {prefix}{default} => none\n" if other == name else "")
                            for other in names
                        )
                        hits = list(catch_all_hits(path, code))
                        self.assertEqual([hit.rule for hit in hits], ["silent-default"])
                        self.assertIn(name, hits[0].text)


if __name__ == "__main__":
    unittest.main()
