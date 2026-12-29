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

    def test_each_match_requires_a_decision(self):
        for path, names in COMPLETE_MATCHES.items():
            for name in names:
                for default in ("_", "unknown", "(ignored : Effect)"):
                    with self.subTest(name=name, default=default):
                        code = "".join(
                            f"def {other} := match effect with\n  | .checkpoint => none\n"
                            + (f"  | {default} => none\n" if other == name else "")
                            for other in names
                        )
                        hits = list(catch_all_hits(path, code))
                        self.assertEqual([hit.rule for hit in hits], ["silent-default"])
                        self.assertIn(name, hits[0].text)


if __name__ == "__main__":
    unittest.main()
