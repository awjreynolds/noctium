"""Check that a theorem cannot assume an untested reader of compiler output. No Lean."""
import json
from pathlib import Path
import sys
import tempfile
import unittest
from unittest import mock

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts/proofs"))
import reader_assumptions as assumptions

THEOREM = ("Claim.sound", "proofs.Claim", {"Noctium.Verification.Json.decode"})
MISSING = ["Claim.sound: no checker shows that Noctium.Verification.Json.decode accepts fresh compiler output"]


class ReaderAssumptions(unittest.TestCase):
    def setUp(self):
        directory = tempfile.TemporaryDirectory()
        self.addCleanup(directory.cleanup)
        self.root = Path(directory.name)
        for name in ("docs", "profiles", "tests", "proofs"):
            (self.root / name).mkdir()
        (self.root / "README.md").write_text("")

    def test_each_driver_gets_a_fresh_process(self):
        modules = [f"scripts.proofs.Driver{i}" for i in range(5)]

        def analyse(lean, root, mode, module):
            self.assertEqual(mode, "drivers")
            return [("imports", module, {module}), ("main", module, set())]

        with mock.patch.object(assumptions, "analyse", side_effect=analyse):
            checks = assumptions.driver_readers([], self.root, modules, 1)
        self.assertEqual(checks, {module: ({module}, set()) for module in modules})

    def test_direct_library_import_still_requires_a_reached_reader(self):
        module = "scripts.proofs.Replay"
        library = "Noctium.Witness.Semantics"
        theorem = ("Witness.sound", library, {"Noctium.Witness.record"})
        for reads in (set(), theorem[2]):
            rows = [("imports", module, {library, "proofs.Claim"}), ("main", module, reads)]
            with mock.patch.object(assumptions, "analyse", return_value=rows):
                checks = assumptions.driver_readers([], self.root, [module], 1)
            self.assertEqual(checks[module], ({library, "proofs.Claim"}, reads))
            self.assertEqual(bool(assumptions.unsupported([theorem], [checks[module]])), not reads)

    def test_a_checker_must_import_the_theorem_and_run_its_reader(self):
        for checkers, expected in (
            ([({"proofs.Claim"}, {"Noctium.Verification.Json.decode"})], []),
            ([], MISSING),
            ([({"proofs.Other"}, {"Noctium.Verification.Json.decode"})], MISSING),
            ([({"proofs.Claim"}, {"Noctium.Verification.Json.other"})], MISSING),
            ([({"proofs.Claim"}, set()), ({"proofs.Other"}, {"Noctium.Verification.Json.decode"})], MISSING),
        ):
            with self.subTest(checkers=checkers):
                self.assertEqual(assumptions.unsupported([THEOREM], checkers), expected)

    def test_a_reader_of_one_contract_needs_no_import(self):
        for reader, expected in (("Noctium.Claim.decode", 0), ("_private.proofs.Claim.0.Noctium.Claim.row", 0),
                                 ("_private.Noctium.Verification.Json.0.Noctium.Verification.Json.row", 1)):
            with self.subTest(reader=reader):
                found = assumptions.unsupported([("Claim.sound", "proofs.Claim", {reader})],
                                                [({"proofs.Other"}, {reader})])
                self.assertEqual(len(found), expected)
        self.assertEqual(len(assumptions.unsupported(
            [("Claim.sound", "proofs.Claim", {"Noctium.Claim.decode"})], [({"proofs.Claim"}, set())])), 1)

    def test_each_reader_of_a_theorem_is_named(self):
        theorem = ("Claim.sound", "proofs.Claim", {"Noctium.Verification.Json.decode", "Noctium.Verification.Json.plan"})
        found = assumptions.unsupported([theorem], [({"proofs.Claim"}, {"Noctium.Verification.Json.decode"})])
        self.assertEqual(found, [MISSING[0].replace("decode", "plan")])

    def test_a_cited_theorem_selects_its_file(self):
        (self.root / "proofs/Claim.lean").write_text("namespace Noctium.Claim\ntheorem sound : True := trivial\n")
        (self.root / "proofs/Other.lean").write_text("namespace Other\ntheorem long_name : True := trivial\n")
        sources = ["proofs/Claim.lean", "proofs/Other.lean"]
        for text, expected in (
            ("nothing", set()),
            ("See Noctium.Claim.sound.", {"proofs/Claim.lean"}),
            ("See Claim.sound and `long_name`", set(sources)),
            ("The word sound is no citation", set()),
        ):
            with self.subTest(text=text):
                (self.root / "docs/page.md").write_text(text)
                words = assumptions.named_words(self.root)
                self.assertEqual(assumptions.named_sources(self.root, sources, words), expected)

    def test_a_record_can_cite_a_theorem(self):
        (self.root / "docs/record.json").write_text(json.dumps({"declaration": "Noctium.Claim.sound"}))
        self.assertIn("Noctium.Claim.sound", assumptions.named_words(self.root))

    def test_every_plan_gets_an_unknown_field(self):
        (self.root / "claim").mkdir()
        for name, text in (("claim/a.impact.json", '{"state": []}'), ("claim/a.zkir", '{"state": []}')):
            (self.root / name).write_text(text)
        assumptions.add_unknown_field(self.root / "claim")
        self.assertEqual(json.loads((self.root / "claim/a.impact.json").read_text()),
                         {"state": [], "unknownField": None})
        self.assertEqual((self.root / "claim/a.zkir").read_text(), '{"state": []}')

    def test_a_failed_analysis_stops_the_check(self):
        result = mock.Mock(returncode=1, stdout="", stderr="unknown module")
        with mock.patch.object(assumptions.subprocess, "run", return_value=result), \
                self.assertRaisesRegex(RuntimeError, "unknown module"):
            assumptions.analyse(["lean"], self.root, "drivers", "scripts.proofs.Claim")

    def test_files_with_the_same_name_are_read_apart(self):
        def analyse(lean, root, mode, words, modules):
            names = Path(modules).read_text().split()
            if {"proofs.A", "proofs.B"} <= set(names):
                raise RuntimeError("import failed, environment already contains 'x'")
            return [(name, name, {"r"}) for name in names]
        sources = {"proofs/A.lean", "proofs/B.lean", "proofs/C.lean"}
        with mock.patch.object(assumptions, "analyse", side_effect=analyse):
            rows = assumptions.cited_theorems([], self.root, sources, {"a"}, self.root)
        self.assertEqual({name for name, _, _ in rows}, {"proofs.A", "proofs.B", "proofs.C"})
        with mock.patch.object(assumptions, "analyse", side_effect=RuntimeError("unknown module")), \
                self.assertRaisesRegex(RuntimeError, "unknown module"):
            assumptions.cited_theorems([], self.root, sources, {"a"}, self.root)

    def test_a_row_keeps_its_readers(self):
        result = mock.Mock(returncode=0, stdout="a\tm\tr\ts\nb\tn\n", stderr="")
        with mock.patch.object(assumptions.subprocess, "run", return_value=result):
            self.assertEqual(assumptions.analyse(["lean"], self.root),
                             [("a", "m", {"r", "s"}), ("b", "n", set())])


if __name__ == "__main__":
    unittest.main()
