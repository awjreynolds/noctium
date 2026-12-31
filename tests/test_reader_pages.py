"""Planted faults for the pages that a new reader sees first."""

from pathlib import Path
import re
import runpy
import shutil
import tempfile
import unittest
from unittest.mock import patch

EVERY_PULL_REQUEST = True
ROOT = Path(__file__).resolve().parents[1]
CHECK = runpy.run_path(str(ROOT / "scripts/check-reader-pages.py"))
TRACKED = CHECK["tracked"](ROOT)
INDEX = "proofs/README.md"
PROOF_SCRIPTS = {
    CHECK["linked"](INDEX, target)
    for target in re.findall(r"\]\(([^)]+\.sh)\)", (ROOT / INDEX).read_text())
}
README, COMPILER, PICTURE = CHECK["README"], CHECK["COMPILER"], CHECK["PICTURE"]


class ReaderPages(unittest.TestCase):
    def setUp(self):
        self.directory = tempfile.TemporaryDirectory()
        self.addCleanup(self.directory.cleanup)
        self.root = Path(self.directory.name).resolve()
        for folder in ("Noctium", "examples", "docs/guide", "tests/exercises", "tests/guide-cases"):
            (self.root / folder).parent.mkdir(parents=True, exist_ok=True)
            (self.root / folder).symlink_to(ROOT / folder)
        (self.root / "proofs").mkdir()
        for path in (ROOT / "proofs").glob("*.lean"):
            (self.root / "proofs" / path.name).symlink_to(path)
        for name in {
            *CHECK["PAGES"],
            PICTURE,
            INDEX,
            *PROOF_SCRIPTS,
            *(path for path, _ in CHECK["AXIOM_LISTS"].values()),
            CHECK["CAPABILITIES"],
            CHECK["GLOSSARY"],
            CHECK["TARGET"],
            CHECK["RELEASES"],
            *CHECK["WORKFLOWS"],
            "lean-toolchain",
            "runtime/Cargo.toml",
            "runtime/src/plan.rs",
            CHECK["CONTRIBUTE"],
            CHECK["RECORDED_COMPARISON"],
            CHECK["DISHONEST"],
            CHECK["BYTE_CASES"],
            CHECK["REPORT"],
            CHECK["NATIVE_PROOFS"],
        }:
            (self.root / name).parent.mkdir(parents=True, exist_ok=True)
            if not (self.root / name).exists():
                shutil.copy(ROOT / name, self.root / name)
        self.assertEqual(CHECK["errors"](self.root), [])

    def refused(self, name, text, check="errors"):
        path = self.root / name
        original = path.read_text()
        self.assertNotEqual(original, text)
        path.write_text(text)
        try:
            found = CHECK[check](self.root)
        except ValueError as error:
            found = [str(error)]
        path.write_text(original)
        return found

    def spans(self, name, pattern, group=1):
        text = (self.root / name).read_text()
        found = [match.span(group) for match in re.finditer(pattern, text, re.MULTILINE)]
        self.assertTrue(found, pattern)
        return text, found

    def refuse_each(self, name, pattern, new, message, group=1, check="errors"):
        text, found = self.spans(name, pattern, group)
        for start, end in found:
            with self.subTest(name=name, text=text[start:end], new=new):
                changed = self.refused(name, text[:start] + new + text[end:], check)
                self.assertRegex("\n".join(changed), message)

    def test_a_test_names_every_guide_page(self):
        guide = runpy.run_path(str(ROOT / "tests/test_guide_examples.py"))["TokenGuide"]
        for page in guide.tested_apart:
            self.assertTrue((ROOT / f"tests/test_{page.replace('-', '_')}_page.py").is_file(), page)
        self.assertEqual({path.stem for path in (ROOT / "docs/guide").rglob("*.md")},
                         set(guide.pages) | guide.tested_apart)

    def test_the_one_import_for_authors(self):
        def message(name):
            return f"{name}: write 'import Noctium', the one import for authors"

        for name in (
            "examples/SharedPrice/Contract.lean",
            "docs/guide/first.md",
            "tests/exercises/start/Voucher.lean",
            "tests/guide-cases/language.md",
        ):
            folder = next(path for path in (self.root / name).parents if path.is_symlink())
            original = folder.readlink()
            folder.unlink()
            shutil.copytree(original, folder)
            text = (self.root / name).read_text()
            changed = self.refused(name, text.replace("import Noctium\n", "import Noctium.Frontend\n"))
            self.assertEqual(changed, [message(name)])
        recorded = "examples/PrivateClaim.lean"
        text = (self.root / recorded).read_text()
        self.assertEqual(
            self.refused(recorded, text.replace("import Noctium.Frontend\n", "import Noctium\n")),
            [f"{recorded}: remove it from RECORDED_SOURCES, it has no old import"],
        )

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
            for name in {path for path, _ in CHECK["AXIOM_LISTS"].values()}:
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
        self.refuse_each(
            "tests/EffectCallTime.lean", r"``(iff_source_at),", "other", "iff_source_at is missing"
        )

    def test_the_number_of_replayed_entrypoints(self):
        for page in (README, COMPILER):
            self.refuse_each(page, r"on (\d+) entrypoints", "33", "runs the check on .*'main': 31")
            self.refuse_each(page, r"( two more)", " three more", "'weaker': 2")
        self.refuse_each(
            CHECK["CALL_LIST"],
            r'^( +\("NativeSet\.update", updateSets\), )',
            "",
            "'main': 30",
        )
        self.refuse_each(
            CHECK["CALL_LIST"],
            r'^( +\("NativeContractAddress\.identify", identify\))',
            "",
            "'weaker': 1",
        )
        self.refuse_each(
            CHECK["CALL_LIST"],
            r"^    replay directory [^\n]* operation( checkIn)$",
            "",
            "'main': 33",
        )

    def test_every_fact_of_the_readme(self):
        self.refuse_each(
            README, r"^(Noctium is a compiler)", "Noctium has a compiler", "first sentence"
        )
        self.refuse_each(README, r"^(# Noctium)$", "# A compiler", "first sentence")
        text = (self.root / README).read_text()
        found = self.refused(README, text + "\nComparisons with `<` and `<=` are not in it.")
        self.assertIn("README.md: say whether the check covers `<` and `<=`", found)
        for group in (1, 2):
            self.refuse_each(README, r"(\d+) of \[(\d+) listed", "7", "0 of 220 rows", group)
        self.refuse_each(
            CHECK["CAPABILITIES"], r'"status": "(needs evidence)"', "accepted", "1 of 220 rows"
        )
        text = (self.root / README).read_text()
        room = CHECK["README_WORDS"] - len(text.split())
        self.assertEqual(self.refused(README, text + "\n" + "word " * room), [])
        self.assertRegex("\n".join(self.refused(README, text + "\n" + "word " * (room + 1))), "601 words")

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
                r"(noctium compile does not run this check\. noctium test runs it\.)",
                "",
                "whether the compiler runs",
            )
        for form in [*CHECK["WITHOUT_RULE"], "`boolAnd`"]:
            text = (self.root / COMPILER).read_text()
            found = self.refused(COMPILER, text + f"\nThe check has no rule for {form}.")
            self.assertIn(f"{COMPILER}: the check has no rule for []", found)

    def with_changed_folder(self, folder, name, text):
        if (self.root / folder).is_symlink():
            (self.root / folder).unlink()
            shutil.copytree(ROOT / folder, self.root / folder)
        else:
            (self.root / name).unlink()
        (self.root / name).write_text(text)
        return "\n".join(CHECK["errors"](self.root))

    def test_a_compiler_that_runs_the_check(self):
        source = (ROOT / "Noctium/Compiler.lean").read_text()
        found = self.with_changed_folder(
            "Noctium", "Noctium/Compiler.lean", source + "\nopen EffectCall\n"
        )
        self.assertIn(
            "whether the compiler runs the check ['Noctium/Cli.lean', 'Noctium/Compiler.lean']", found
        )

    def test_a_test_command_that_does_not_run_the_check(self):
        source = (ROOT / "Noctium/Cli.lean").read_text()
        found = self.with_changed_folder(
            "Noctium", "Noctium/Cli.lean", source.replace("EffectCall", "Other")
        )
        for page in (README, COMPILER):
            self.assertIn(f"{page}: say whether the compiler runs the check []", found)

    def test_a_check_that_loses_a_rule(self):
        source = (ROOT / CHECK["RULES"]).read_text()
        for form in set(CHECK["WITHOUT_RULE"].values()):
            CHECK["lean_text"].cache_clear()
            changed = source.replace(f"| _, .{form} ", "| _, .other ")
            self.assertNotEqual(source, changed)
            found = self.with_changed_folder("proofs", CHECK["RULES"], changed)
            missing = sorted(name for name, rule in CHECK["WITHOUT_RULE"].items() if rule == form)
            self.assertIn(f"the check has no rule for {missing}", found)
            self.assertEqual("say whether the check covers" in found, form == "ult")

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
        text = (self.root / trust).read_text()
        for name in ("ledger", "ZKIR"):
            found = self.refused(trust, text + f"\nThe two {name} commits differ.")
            self.assertIn(f"{trust}: say whether the two {name.lower()} commits differ", found)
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
        comparison = r"compared the model with ZKIR [\w.-]+, revision `(\w{40})`"
        for name, changed in (
            (CHECK["RECORDED_COMPARISON"], comparison),
            (releases, r'"name": "zkir",[^}]*?"commit": "([^"]+)"'),
        ):
            self.refuse_each(name, changed, "0" * 40, "whether the two zkir commits differ")
        self.refuse_each(
            releases,
            r'"name": "ledger",[^}]*?"commit": "([^"]+)"',
            "a2b3012" + "8" * 33,
            "whether the two ledger commits differ",
        )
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
        text = (self.root / page).read_text()
        self.refuse_each(page, r"(^## \d\. [^§]*?)(?=^## )", "", "five theorems")
        blocks = [match.span() for match in re.finditer(r"^```lean\n.*?^```\n", text, re.M | re.S)]
        links = [
            match.span()
            for match in re.finditer(r"(?<=\n\n)\[`\w+`\]\([^)]+\)(?=\n\n```lean)", text)
        ]
        self.assertEqual((len(blocks), len(links)), (5, 5))
        for number, (start, end) in enumerate(blocks):
            self.assertRegex(
                "\n".join(self.refused(page, text[:start] + text[end:])), "one statement"
            )
            for other, (first, last) in enumerate(blocks):
                if other != number:
                    changed = text[:start] + text[first:last] + text[end:]
                    self.assertRegex("\n".join(self.refused(page, changed)), "one statement")
        for number, (start, end) in enumerate(links):
            for other, (first, last) in enumerate(links):
                if other != number:
                    changed = text[:start] + text[first:last] + text[end:]
                    self.assertRegex("\n".join(self.refused(page, changed)), "theorem must be")

    def test_every_theorem_command(self):
        page = CHECK["THEOREMS"]
        command = r"^((?:bash|lake) [^\n]+)$"
        self.assertEqual(len(re.findall(command, (self.root / page).read_text(), re.M)), 8)
        for new in ("", "echo done", "lake build", CHECK["CALL_SCRIPT"] + " -h"):
            self.refuse_each(page, command, new, "commands must be")
        for _, commands in CHECK["SECTIONS"]:
            for line in commands:
                name = next(
                    name for name in CHECK["WORKFLOWS"] if line in (ROOT / name).read_text()
                )
                for new in (f"echo {line}", f"# {line}"):
                    self.refuse_each(
                        name, rf"^ +(?:run: )?({re.escape(line)})$", new, "no workflow step"
                    )

    def test_the_library_commands_run_before_any_replay(self):
        text = (self.root / CHECK["WORKFLOWS"][0]).read_text()
        step = "      - name: Check the published library theorems"
        start = text.index(step)
        end = text.index("      - name:", start + len(step))
        moved = text[:start] + text[end:]
        place = moved.index("      - name:", moved.index("bash scripts/proofs/replay-shipped"))
        found = self.refused(CHECK["WORKFLOWS"][0], moved[:place] + text[start:end] + moved[place:])
        self.assertIn("docs/proofs.md: a replay runs before the library commands", found)

    def test_the_scope_of_the_scalar_theorem(self):
        page = CHECK["THEOREMS"]
        self.refuse_each(
            page,
            r"(Unlike the first theorem, it does not compare events or the transcript\.)",
            "",
            "the outcome is",
        )
        self.refuse_each(
            page,
            r"\*\*Says\*\*: (the circuit accepts a call exactly when)",
            "with the same events, the circuit accepts a call exactly when",
            "the outcome is",
        )
        for name in CHECK["SCALAR_PREMISES"]:
            self.refuse_each(page, rf"^(- \[`{name}`\][^\n]*\n)", "", "link the premises")
        self.refuse_each(
            page, r"(starts with no events, mints or coin claims)", "is valid", "first state"
        )

    def test_the_missing_size_limits_of_the_ledger_model(self):
        message = "lacks the two size limits"
        for page in (README, CHECK["TRUST"], CHECK["THEOREMS"]):
            text = (self.root / page).read_text()
            for part in (
                "two size limits",
                "not yet shown that no accepted contract reaches",
            ):
                with self.subTest(page=page, part=part):
                    found = self.refused(page, text + "\n" + part)
                    self.assertIn(f"{page}: say whether the ledger model {message}", found)
        source = (ROOT / CHECK["MACHINE"]).read_text()
        for item in ("def eqLimit : Nat := 64", "def logLimit : Nat := 1024",
                     "dataSize ≤ logLimit", "a.serializedSize ≤ eqLimit ∨ b.serializedSize ≤ eqLimit"):
            changed = source.replace(item, "false")
            self.assertNotEqual(source, changed)
            self.assertEqual(self.with_changed_folder("proofs", CHECK["MACHINE"], changed).count(message), 3)

    def test_an_accepted_call_also_runs_its_ledger_instructions(self):
        self.refuse_each(
            COMPILER,
            r"( and whose published ledger instructions also run from the given state)",
            "",
            "needs its ledger instructions to run",
        )

    def test_no_unseen_work_on_a_page_for_readers(self):
        for page in (README, CHECK["TRUST"], CHECK["THEOREMS"]):
            text = (self.root / page).read_text()
            self.assertIn(
                f"{page}: name work that this tree shows, not work under way",
                self.refused(page, text + "\nA repair is under way.\n"),
            )

    def test_no_absolute_claim_about_midnight(self):
        page = CHECK["TRUST"]
        for subject in ("Midnight's proof system", "Hash and curve functions"):
            row = rf"^\| {subject}[^|]*\| ([^|]+) \|"
            self.refuse_each(
                page, row, "Nobody can make a proof for a false statement.", "state the limit"
            )
            self.refuse_each(
                page, row, "Two different inputs do not share a hash.", "state the limit"
            )
            self.refuse_each(page, rf"^(\| {subject}.*\n)", "", "state the limit")

    def copied(self, name):
        """Replace the linked folder of a file by a copy that a test may change."""
        for folder in (self.root / name).parents:
            if folder.is_symlink():
                original = folder.readlink()
                folder.unlink()
                shutil.copytree(original, folder)

    def test_every_sentence_that_a_source_decides(self):
        check = "stated_errors"
        for page, sentence, source, pattern, present in CHECK["STATED"]:
            self.copied(page)
            self.copied(source)
            message = f"{page}: {source} decides this sentence: {sentence}"
            text = (self.root / page).read_text()
            code = (self.root / source).read_text()
            with self.subTest(sentence=sentence, source=source):
                self.assertIn(message, self.refused(page, text.replace(sentence, "")))
                if present:
                    changed = re.sub(pattern, "\n", code)
                    self.assertIn(message, self.refused(source, changed, check))
        for source, rule in (
            ("Noctium/Verification/EntryValues.lean", "theorem value_inv "),
            ("Noctium/Verification/EntryAcceptTactic.lean", "``Expr.inv "),
        ):
            text = (self.root / source).read_text()
            with self.subTest(source=source, rule=rule):
                found = "\n".join(self.refused(source, text + rule, check))
                self.assertIn("decides this sentence", found)

    def test_every_reason_without_a_trial(self):
        page, source = CHECK["TESTING"], CHECK["DISHONEST"]
        self.copied(page)
        message = "mark as not tried"
        for pattern, new in (
            (r"^\| [^|]+ \| (Not tried\.)", "Tried."),
            (r"^\| ([^|]+) \| Not tried\.", "other"),
            (r"^\| [^|]+ \| ()(?!Not tried|-|Meaning)", "Not tried. "),
        ):
            self.refuse_each(page, pattern, new, message, check="untried_errors")
        calls = r'self\.untried\(("[^"]+"|\w+),'
        self.refuse_each(source, calls, '"NEW"', message, check="untried_errors")
        self.assertIn(message, "\n".join(self.refused(source, "")))

    def test_two_types_with_the_same_bytes(self):
        page = CHECK["BYTES"]
        self.copied(page)
        sentence = rf"({re.escape(CHECK['SAME_BYTES'])})"
        self.refuse_each(page, sentence, "", "share their bytes")
        number = r'"id": "uint8/1",[^}]*\}[^}]*?"bytes": "([^"]+)"'
        self.refuse_each(CHECK["BYTE_CASES"], number, "000002", "share their bytes")

    def test_a_trust_page_that_grows(self):
        text = (self.root / CHECK["TRUST"]).read_text()
        spare = CHECK["TRUST_WORDS"] - len(text.split())
        self.assertGreaterEqual(spare, 0)
        found = self.refused(CHECK["TRUST"], text + " word" * (spare + 1))
        self.assertIn("words, at most", "\n".join(found))

    def test_every_theorem_of_the_proof_index(self):
        text = (self.root / INDEX).read_text()
        rows = re.findall(r"^\| (?!Subject|---).*$", text, re.M)
        self.assertEqual(len(rows), 11)
        self.refuse_each(
            INDEX, r"^\| .*\| (\[`\w+`\]\([^)]+\)) \|", "", "name a theorem and its script"
        )
        self.refuse_each(INDEX, r"^\| .*\[`(\w+)`\]\(", "absent_name", "has no theorem")
        self.refuse_each(
            INDEX, r"^\| .*\]\((\w+\.lean)\)", "ByteTotalMigration.lean", "has no theorem"
        )
        self.refuse_each(
            INDEX, r"^\| .*\]\(([^)]+\.sh)\)", "../lean-toolchain.sh", "does not compile"
        )
        whole = {
            CHECK["linked"](INDEX, re.search(r"\]\(([^)]+\.sh)\)", row)[1]): row for row in rows
        }
        for script in whole:
            found = self.refused(script, "set -e\n")
            self.assertRegex("\n".join(found), "the script does not compile")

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
        return sorted(name for name in folders if name[0] != ".")

    def test_every_entry_of_every_directory_readme(self):
        self.assertEqual(self.index("sdk"), "")
        for folder in self.indexed_folders():
            text = (ROOT / folder / "README.md").read_text()
            parts = {name.split("/")[1] for name in TRACKED if name.startswith(folder + "/")}
            first, end = 0, len(text)
            if folder in CHECK["LONG_PAGES"]:
                first = text.index(CHECK["PARTS"])
                end = text.index("\n## ", first)
            entries = [
                match
                for match in re.finditer(r"`([^`\n ]+)`", text)
                if first <= match.start() < end and match[1].strip("/") in parts or "*" in match[1]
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

    def with_catch_all(self, folder, text):
        if folder in CHECK["LONG_PAGES"]:
            return text.replace(CHECK["PARTS"], CHECK["PARTS"] + "\n- `*`\n")
        return text + "\n- `*`\n"

    def test_a_new_part_a_catch_all_and_a_long_readme(self):
        for folder in self.indexed_folders():
            text = (ROOT / folder / "README.md").read_text()
            with self.subTest(folder):
                self.assertIn(
                    f"{folder}/README.md: new/ is not listed",
                    self.index(folder, extra=[f"{folder}/new/file"]),
                )
                self.assertIn(
                    "* matches every file", self.index(folder, self.with_catch_all(folder, text))
                )
                if folder not in CHECK["LONG_PAGES"]:
                    self.assertIn("more than 25 lines", self.index(folder, text + "\n" * 25))
        self.assertIn(
            "proofs/README.md: NewTopic.lean is not listed",
            self.index("proofs", extra=["proofs/NewTopic.lean"]),
        )

    def test_every_guide_page_is_on_the_list_of_a_test(self):
        guide = runpy.run_path(str(ROOT / "tests/test_guide_examples.py"))["TokenGuide"]
        pages = {page.stem for page in (ROOT / "docs/guide").rglob("*.md")}
        self.assertEqual(pages, {*guide.pages, *guide.tested_apart})

    def test_a_new_directory_without_a_readme(self):
        with patch.object(Path, "is_file", lambda path: path.parent.name != "sdk"):
            self.assertEqual(self.index("sdk"), "sdk: no README.md")


if __name__ == "__main__":
    unittest.main()
