import re
import unittest
from pathlib import Path

EVERY_PULL_REQUEST = True


class LanguageGuidanceTests(unittest.TestCase):
    def test_refused_rows_show_both_spellings(self):
        for page in (Path(__file__).resolve().parents[1] / "docs/language").glob("*.md"):
            for line in page.read_text().splitlines():
                if " | Refused | " in line:
                    with self.subTest(page=page.name, row=line):
                        example, meaning = line.split(" | ")[:2]
                        refused = re.match(r"Reject `([^`]+)`\. The link shows the correction\.", meaning)
                        self.assertIsNotNone(refused)
                        self.assertNotEqual(refused[1], example.split("`")[1])

    def test_entry_expression_and_replay_limits(self):
        directory = Path(__file__).resolve().parents[1] / "docs/language"
        for page, kind, terms in [
            ("construction", "nlconstructorinitAssert_,_", ("refuseDeploy", "noctium test")),
            ("storage", "nlstateSet_:_", ("tags s key", "Bool")),
            ("expressions", "nlexprIf_Then_Else_", ("witness", "ite(")),
            ("effects", "nleffectAssertMissing(_[_]),_", ("stored zero", "refuse s")),
            ("bytes", "nlexprPersistentHashVector32([_])", ("SHA-256", "concatenat")),
            ("bytes", "nlexprToBytes32(_)", ("little-endian", "Native")),
        ]:
            with self.subTest(kind=kind):
                rows = (directory / f"{page}.md").read_text().splitlines()
                meaning, = [line.split(" | ")[1] for line in rows if line.endswith(f" {kind} -->")]
                for term in terms:
                    self.assertIn(term, meaning)


if __name__ == "__main__":
    unittest.main()
