"""Planted faults for the pages that a new reader sees first."""

from pathlib import Path
import re
import runpy
import shutil
import tempfile
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
CHECK = runpy.run_path(str(ROOT / "scripts/check-reader-pages.py"))
TRACKED = CHECK["tracked"](ROOT)
README, COMPILER, PICTURE = CHECK["README"], CHECK["COMPILER"], CHECK["PICTURE"]


class ReaderPages(unittest.TestCase):
    def setUp(self):
        self.directory = tempfile.TemporaryDirectory()
        self.addCleanup(self.directory.cleanup)
        self.root = Path(self.directory.name).resolve()
        for folder in ("Noctium", "proofs", "examples"):
            (self.root / folder).symlink_to(ROOT / folder)
        for name in {
            *CHECK["PAGES"],
            PICTURE,
            CHECK["LIBRARY_LIST"],
            CHECK["CAPABILITIES"],
            CHECK["GLOSSARY"],
            CHECK["TARGET"],
            CHECK["RELEASES"],
            *CHECK["WORKFLOWS"],
            "lean-toolchain",
            "runtime/Cargo.toml",
            "runtime/src/lib.rs",
            CHECK["CONTRIBUTE"],
            *CHECK["REPLAYS"].values(),
        }:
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
        self.refuse_each(
            PICTURE, r"<g data-stage[^§]*?</text>\n<text[^>]*>([^<]+)<", "Other", "differs"
        )

    def test_every_token_of_the_lean_text(self):
        for page in CHECK["PAGES"]:
            text = (self.root / page).read_text()
            for block in CHECK["BLOCK"].finditer(text):
                for token in re.finditer(r"\S+", block[1]):
                    start, end = (block.start(1) + place for place in token.span())
                    with self.subTest(page=page, token=token[0]):
                        self.assertTrue(self.refused(page, text[:start] + text[end:]))

    def test_every_named_declaration(self):
        for page in (README, COMPILER, CHECK["THEOREMS"]):
            self.refuse_each(
                page, r"\[`([\w.]+)`\]\([^)#\s]+\.lean\)", "absent_name", "does not declare"
            )

    def test_every_axiom(self):
        for axiom in CHECK["AXIOMS"]:
            self.refuse_each(COMPILER, rf"axioms[^\n]*(`{re.escape(axiom)}`)", "", "axioms")
            for name in {CHECK["LIBRARY_LIST"], *CHECK["REPLAYS"].values()}:
                self.refuse_each(
                    name,
                    rf"unless \[[^\]]*``({re.escape(axiom)})[^\]]*\]\.contains",
                    "Lean.trustCompiler",
                    "allowed axioms differ",
                )
        self.refuse_each(COMPILER, r"uses three axioms[^:]*: ()", "`sorryAx`, ", "axioms")

    def test_every_published_theorem_stays_on_its_list(self):
        self.refuse_each(
            CHECK["LIBRARY_LIST"],
            r"``(Noctium\.[\w.]+)",
            "Noctium.other",
            "missing from tests/PublishedTheorems.lean",
        )
        self.refuse_each(
            CHECK["CALL_LIST"], r"^      ``(iff_source),", "other", "iff_source is missing"
        )

    def test_the_number_of_replayed_entrypoints(self):
        for page in (README, COMPILER):
            self.refuse_each(page, r"on (\d+) entrypoints", "34", "replay checks 33")
        self.refuse_each(
            CHECK["CALL_LIST"],
            r'^( +\("NativeSet\.update", updateSets\), )',
            "",
            "replay checks 32",
        )

    def test_every_fact_of_the_readme(self):
        self.refuse_each(
            README, r"^(Noctium is a compiler)", "Noctium has a compiler", "first sentence"
        )
        self.refuse_each(README, r"^(# Noctium)$", "# A compiler", "first sentence")
        self.refuse_each(
            README, r"(Comparisons with `<` and `<=` are not in it\.)", "", "covers `<`"
        )
        for group in (1, 2):
            self.refuse_each(README, r"(\d+) of \[(\d+) listed", "7", "0 of 220 rows", group)
        self.refuse_each(
            CHECK["CAPABILITIES"], r'"status": "(needs evidence)"', "accepted", "1 of 220 rows"
        )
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
        for page in (README, COMPILER):
            self.refuse_each(
                page,
                r"(The compiler does not run this check today\.)",
                "",
                "whether the compiler runs",
            )
        for form in CHECK["WITHOUT_RULE"]:
            self.refuse_each(
                COMPILER, rf"has no rule for[^.\n]*({re.escape(form)})", "", "no rule for"
            )
        self.refuse_each(COMPILER, r"has no rule for ()", "`boolAnd`, ", "no rule for")

    def with_changed_folder(self, folder, name, text):
        (self.root / folder).unlink()
        shutil.copytree(ROOT / folder, self.root / folder)
        (self.root / name).write_text(text)
        return "\n".join(CHECK["errors"](self.root))

    def test_a_compiler_that_runs_the_check(self):
        source = (ROOT / "Noctium/Compiler.lean").read_text()
        found = self.with_changed_folder(
            "Noctium", "Noctium/Compiler.lean", source + "\nopen EffectCall\n"
        )
        self.assertIn("whether the compiler runs the check ['Noctium/Compiler.lean']", found)

    def test_a_check_that_gains_a_rule(self):
        source = (ROOT / CHECK["RULES"]).read_text()
        found = self.with_changed_folder(
            "proofs",
            CHECK["RULES"],
            source.replace(
                "    | _, _ => none", "    | _, .ult left right => none\n    | _, _ => none"
            ),
        )
        self.assertIn("the check has no rule for ['`boolNot`', '`boolOr`', '`boolXor`']", found)
        self.assertIn("README.md: say whether the check covers `<` and `<=`", found)

    def test_every_pin_of_the_trust_page(self):
        trust, releases = CHECK["TRUST"], CHECK["RELEASES"]
        for group in (1, 2, 3, 4, 5):
            self.refuse_each(
                trust,
                r"\| `(midnight-\w+)` at `(\w+)` \| `(midnight-\w+)` at `(\w+)`, tag "
                r"`([^`]+)` \|",
                "other",
                "model .*, build",
                group,
            )
        self.refuse_each(trust, r"(The two ledger commits differ\.)", "", "say whether")
        self.refuse_each(trust, r"kernel, (\S+) \|", "4.1.0", "uses Lean")
        self.refuse_each(trust, r"local node uses ledger ([\w.-]+),", "9", "local node uses")
        self.refuse_each("lean-toolchain", r":v(.*)$", "4.99.0", "uses Lean 4.99.0")
        for name in ("ledger", "zkir"):
            package = rf'"name": "{name}",[^}}]*?'
            self.refuse_each(releases, package + r'"tag": "([^"]+)"', "other", "build")
            self.refuse_each(releases, package + r'"commit": "([^"]+)"', "0" * 40, f"{name} model")
        self.refuse_each(
            releases, r'"name": "node",[^}]*?"ledger": "([^"]+)"', "9", "local node uses"
        )
        self.refuse_each(CHECK["TARGET"], r'"revision": "([^"]+)"', "0" * 40, "zkir model")
        self.refuse_each(
            "runtime/Cargo.toml", r'^ledger = .*tag = "([^"]+)"', "other", "does not use only"
        )

    def test_the_axioms_of_the_trust_and_theorem_pages(self):
        for page in (CHECK["TRUST"], CHECK["THEOREMS"]):
            for axiom in CHECK["AXIOMS"]:
                self.refuse_each(page, rf"axioms[^\n]*(`{re.escape(axiom)}`)", "", "axioms")
            self.refuse_each(page, r"axioms:? ()`", "`sorryAx`, ", "axioms")

    def test_every_theorem_section(self):
        page = CHECK["THEOREMS"]
        self.refuse_each(page, r"(^## \d\. [^§]*?)(?=^## )", "", "five theorems")
        self.refuse_each(page, r"^```sh\n([^`]*?)\n```$", "lake build", "the command must run")
        self.refuse_each(
            page, r"^```sh\n()", "bash scripts/absent.sh\n", "no workflow runs scripts/absent.sh"
        )

    def test_every_step_of_the_contribution_guide(self):
        page = CHECK["CONTRIBUTE"]
        self.refuse_each(
            page, r"^\| [1-7] \| \[[^\]]+\]\(([^)]+)\)", "lean-toolchain", "has no counterLessThan"
        )
        self.refuse_each(page, r"^(\| \d \| \[.*\n)", "", "eight numbered steps")
        text = (self.root / page).read_text()
        for name in ("Build", "Test", "Development checks", "Add an operation", "Send a change"):
            changed = text.replace(f"\n## {name}\n", "\n## Set up your agent\n")
            self.assertIn(f"{page}: a person's steps come first", self.refused(page, changed))

    def index(self, folder, text=None, extra=(), without=()):
        names = [name for name in TRACKED if name not in without] + list(extra)
        root = self.root / "index"
        for name in {name.partition("/")[0] for name in names if "/" in name and name[0] != "."}:
            (root / name).mkdir(parents=True, exist_ok=True)
            source = ROOT / name / "README.md"
            (root / name / "README.md").write_text(source.read_text() if source.exists() else "")
        if text is not None:
            (root / folder / "README.md").write_text(text)
        return "\n".join(CHECK["all_index_errors"](root, names))

    def indexed_folders(self):
        folders = {name.partition("/")[0] for name in TRACKED if "/" in name}
        return sorted(name for name in folders - CHECK["OPEN_INDEXES"] if name[0] != ".")

    def test_every_entry_of_every_directory_readme(self):
        self.assertEqual(self.index("sdk"), "")
        for folder in self.indexed_folders():
            text = (ROOT / folder / "README.md").read_text()
            parts = {name.split("/")[1] for name in TRACKED if name.startswith(folder + "/")}
            entries = [
                match
                for match in re.finditer(r"`([^`\n ]+)`", text)
                if match[1].strip("/") in parts or "*" in match[1]
            ]
            self.assertTrue(entries)
            for match in entries:
                with self.subTest(folder=folder, entry=match[1]):
                    start, end = match.span(1)
                    renamed = "absent/" if match[1].endswith("/") else "absent.file"
                    self.assertIn(
                        f"{renamed} is no part of {folder}",
                        self.index(folder, text[:start] + renamed + text[end:]),
                    )
                    self.assertIn(
                        "is not listed",
                        self.index(
                            folder,
                            "\n".join(line for line in text.splitlines() if match[0] not in line),
                        ),
                    )

    def test_a_new_part_a_catch_all_and_a_long_readme(self):
        for folder in self.indexed_folders():
            text = (ROOT / folder / "README.md").read_text()
            with self.subTest(folder):
                self.assertIn(
                    f"{folder}/README.md: new/ is not listed",
                    self.index(folder, extra=[f"{folder}/new/file"]),
                )
                self.assertIn("* matches every file", self.index(folder, text + "\n- `*`\n"))
                self.assertIn("more than 25 lines", self.index(folder, text + "\n" * 25))
        self.assertIn(
            "proofs/README.md: NewTopic.lean is not listed",
            self.index("proofs", extra=["proofs/NewTopic.lean"]),
        )

    def test_a_new_directory_without_a_readme(self):
        with patch.object(Path, "is_file", lambda path: path.parent.name != "sdk"):
            self.assertEqual(self.index("sdk"), "sdk: no README.md")


if __name__ == "__main__":
    unittest.main()
