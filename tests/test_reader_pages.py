"""Planted faults for the pages that a new reader sees first."""

from pathlib import Path
import re
import runpy
import shutil
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
CHECK = runpy.run_path(str(ROOT / "scripts/check-reader-pages.py"))
README, COMPILER, PICTURE = CHECK["README"], CHECK["COMPILER"], CHECK["PICTURE"]


class ReaderPages(unittest.TestCase):
    def setUp(self):
        self.directory = tempfile.TemporaryDirectory()
        self.addCleanup(self.directory.cleanup)
        self.root = Path(self.directory.name).resolve()
        for folder in ("Noctium", "proofs", "examples"):
            (self.root / folder).symlink_to(ROOT / folder)
        for name in {*CHECK["PAGES"], PICTURE, CHECK["LIBRARY_LIST"], CHECK["CAPABILITIES"],
                     CHECK["GLOSSARY"], CHECK["TARGET"],
                     *CHECK["REPLAYS"].values()}:
            (self.root / name).parent.mkdir(parents=True, exist_ok=True)
            if not (self.root / name).exists():
                shutil.copy(ROOT / name, self.root / name)
        self.assertEqual(CHECK["errors"](self.root), [])

    def refused(self, name, text):
        path = self.root / name
        original = path.read_text()
        self.assertNotEqual(original, text)
        path.write_text(text)
        try:
            found = CHECK["errors"](self.root)
        except ValueError as error:
            found = [str(error)]
        path.write_text(original)
        return found

    def spans(self, name, pattern, group=1):
        text = (self.root / name).read_text()
        found = [match.span(group) for match in re.finditer(pattern, text, re.MULTILINE)]
        self.assertTrue(found, pattern)
        return text, found

    def refuse_each(self, name, pattern, new, message, group=1):
        text, found = self.spans(name, pattern, group)
        for start, end in found:
            with self.subTest(name=name, text=text[start:end], new=new):
                changed = self.refused(name, text[:start] + new + text[end:])
                self.assertRegex("\n".join(changed), message)

    def test_every_stage_name_and_status(self):
        row = r"^\| ((?:\d\. |Rust|Midnight p)[^|]+) \| [^|]+ \| ([^|]+) \|"
        different = "name different stages"
        for group in (1, 2):
            self.refuse_each(COMPILER, row, "Proved so", different, group)
        text, found = self.spans(COMPILER, r"^(\| (?:\d\. |Rust|Midnight p).*\n)")
        for start, end in found:
            for changed in (text[:start] + text[end:], text[:end] + text[start:end] + text[end:]):
                self.assertRegex("\n".join(self.refused(COMPILER, changed)), different)

    def test_every_stage_of_the_picture(self):
        for field in ("stage", "name", "status"):
            self.refuse_each(PICTURE, rf'data-{field}="([^"]+)"', "9", "differs|different")
        self.refuse_each(PICTURE, r"^(<g data-stage=[^§]*?</g>\n)", "", "different stages")
        self.refuse_each(PICTURE, r"<g data-stage[^§]*?<text[^>]*>([^<]+)<", "Other", "differs")
        self.refuse_each(PICTURE, r"<g data-stage[^§]*?</text>\n<text[^>]*>([^<]+)<", "Other",
                         "differs")

    def test_every_token_of_the_lean_text(self):
        for page in CHECK["PAGES"]:
            text = (self.root / page).read_text()
            for block in CHECK["BLOCK"].finditer(text):
                for token in re.finditer(r"\S+", block[1]):
                    start, end = (block.start(1) + place for place in token.span())
                    with self.subTest(page=page, token=token[0]):
                        self.assertTrue(self.refused(page, text[:start] + text[end:]))

    def test_every_named_declaration(self):
        for page in CHECK["PAGES"]:
            self.refuse_each(page, r"\[`([\w.]+)`\]\([^)#\s]+\.lean\)", "absent_name",
                             "does not declare")

    def test_every_axiom(self):
        for axiom in CHECK["AXIOMS"]:
            self.refuse_each(COMPILER, rf"axioms[^\n]*(`{re.escape(axiom)}`)", "", "axioms")
            for name in {CHECK["LIBRARY_LIST"], *CHECK["REPLAYS"].values()}:
                self.refuse_each(name, rf"unless \[[^\]]*``({re.escape(axiom)})[^\]]*\]\.contains",
                                 "Lean.trustCompiler", "allowed axioms differ")
        self.refuse_each(COMPILER, r"uses three axioms[^:]*: ()", "`sorryAx`, ", "axioms")

    def test_every_published_theorem_stays_on_its_list(self):
        self.refuse_each(CHECK["LIBRARY_LIST"], r"``(Noctium\.[\w.]+)", "Noctium.other",
                         "missing from tests/PublishedTheorems.lean|^$")
        self.refuse_each(CHECK["CALL_LIST"], r"^      ``(iff_source),", "other", "iff_source is missing")

    def test_the_number_of_replayed_entrypoints(self):
        for page in CHECK["PAGES"]:
            self.refuse_each(page, r"on (\d+) entrypoints", "34", "replay checks 33")
        self.refuse_each(CHECK["CALL_LIST"], r'^( +\("NativeSet\.update", updateSets\), )', "",
                         "replay checks 32")

    def test_every_fact_of_the_readme(self):
        self.refuse_each(README, r"^(Noctium is a compiler)", "Noctium has a compiler", "first sentence")
        self.refuse_each(README, r"^(# Noctium)$", "# A compiler", "first sentence")
        self.refuse_each(README, r"(Comparisons with `<` and `<=` are not in it\.)", "", "covers `<`")
        for group in (1, 2):
            self.refuse_each(README, r"(\d+) of \[(\d+) listed", "7", "0 of 220 rows", group)
        self.refuse_each(CHECK["CAPABILITIES"], r'"status": "(needs evidence)"', "accepted",
                         "1 of 220 rows")
        text = (self.root / README).read_text()
        room = CHECK["README_WORDS"] - len(text.split())
        self.assertEqual(self.refused(README, text + "word " * room), [])
        self.assertRegex("\n".join(self.refused(README, text + "word " * (room + 1))), "601 words")

    def test_every_version_on_the_first_pages(self):
        for page in (README, CHECK["GLOSSARY"]):
            self.refuse_each(page, r"\bLedger (\d[\w.-]*\w)", "9", "ledger must be")
            self.refuse_each(page, r"\bZKIR (\d[\w.-]*\w)", "version 3", "zkir must be")
        self.refuse_each(CHECK["TARGET"], r'"ledger": "([^"]+)"', "11", "ledger must be 11")
        self.refuse_each(CHECK["TARGET"], r'"zkir": "([^"]+)"', "5", "zkir must be 5")

    def test_what_the_compiler_and_the_check_leave_out(self):
        for page in CHECK["PAGES"]:
            self.refuse_each(page, r"(The compiler does not run this check today\.)", "",
                             "whether the compiler runs")
        for form in CHECK["WITHOUT_RULE"]:
            self.refuse_each(COMPILER, rf"has no rule for[^.\n]*({re.escape(form)})", "",
                             "no rule for")
        self.refuse_each(COMPILER, r"has no rule for ()", "`boolAnd`, ", "no rule for")

    def with_changed_folder(self, folder, name, text):
        (self.root / folder).unlink()
        shutil.copytree(ROOT / folder, self.root / folder)
        (self.root / name).write_text(text)
        return "\n".join(CHECK["errors"](self.root))

    def test_a_compiler_that_runs_the_check(self):
        source = (ROOT / "Noctium/Compiler.lean").read_text()
        found = self.with_changed_folder("Noctium", "Noctium/Compiler.lean",
                                         source + "\nopen EffectCall\n")
        self.assertIn("whether the compiler runs the check ['Noctium/Compiler.lean']", found)

    def test_a_check_that_gains_a_rule(self):
        source = (ROOT / CHECK["RULES"]).read_text()
        found = self.with_changed_folder(
            "proofs", CHECK["RULES"], source.replace("    | _, _ => none",
                                                     "    | _, .ult left right => none\n    | _, _ => none"))
        self.assertIn("the check has no rule for ['`boolNot`', '`boolOr`', '`boolXor`']", found)
        self.assertIn("README.md: say whether the check covers `<` and `<=`", found)


if __name__ == "__main__":
    unittest.main()
