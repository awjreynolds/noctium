"""Check that Lean imports follow the layers and that no new file reaches past private.

uv run --project scripts/code_rules python -B tests/test_lean_coupling.py
"""

from __future__ import annotations

import json
from pathlib import Path
import runpy
import subprocess
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
CHECK = runpy.run_path(str(ROOT / "scripts/check-code-rules.py"))
COUPLING = CHECK["coupling_hits"].__globals__
WRONG, STALE, UNPLACED = "wrong-import", "stale-import-exception", "unplaced-module"
TEST_IMPORT, PRIVATE = "proof-imports-test", "private-reach"
RULES = (WRONG, STALE, UNPLACED, TEST_IMPORT, PRIVATE)
CORE, IMPACT = "Noctium/Frontend/Core.lean", "Noctium.Backend.Impact"
OPENER = (
    "import Lean\nopen Lean Elab Command\n"
    'elab "open_deep " names:ident+ : command => do\n'
    "  let _ := mkPrivateNameCore `Noctium.IR names[0]!.getId\n\n"
    'elab "deep% " name:ident : term => do\n'
    "  return mkConst (mkPrivateNameCore `Noctium.IR name.getId)\n\n"
    'local macro "unfold_deep" : tactic => do\n'
    "  let _ := mkPrivateNameCore `Noctium.IR `a\n"
    "  `(tactic| simp)\n"
)

REFUSED = {
    "library to outside": [
        ("Noctium/IR.lean", "proofs.A"),
        ("Noctium/Verification/A.lean", "tests.A"),
        ("Noctium/Verification.lean", "scripts.A"),
        ("Noctium.lean", "examples.A"),
    ],
    "back end": [
        ("Noctium/Backend/Zkir.lean", target)
        for target in (
            *("Noctium", "Noctium.Helpers.Wire", "Noctium.Witness", "Noctium.Frontend"),
            *("Noctium.Authoring.QuoteCircuit", "Noctium.Compiler", "Noctium.Cli"),
        )
    ],
    "examples": [("examples/A.lean", "proofs.A"), ("examples/a/A.lean", "tests.A")],
    "no proof in the compiler": [
        ("Noctium/Backend/A.lean", "Noctium.Verification.A"),
        ("Noctium/Verification.lean", "Noctium.Verification.A"),
        ("Noctium/Compiler.lean", "Noctium.Verification.A"),
        ("Noctium/Field.lean", "Noctium.Verification.A"),
    ],
    "library proofs": [
        ("Noctium/Verification/A.lean", target)
        for target in (
            *("Noctium", "Noctium.Compiler", "Noctium.Cli", "Noctium.Testing"),
            *("Noctium.Frontend", "Noctium.Authoring", "Noctium.Witness.Semantics"),
        )
    ],
    "IR": [
        ("Noctium/Types/A.lean", "Noctium.Semantics"),
        ("Noctium/IR.lean", "Noctium.Passes"),
    ],
    "before the back end": [
        (source, IMPACT)
        for source in (
            *("Noctium/IR.lean", "Noctium/Semantics.lean", "Noctium/Control.lean", CORE),
            *("Noctium/Witness/Semantics.lean", "Noctium/Authoring.lean"),
        )
    ],
    "front end": [(CORE, "Noctium.Authoring"), (CORE, "Noctium.Authoring.QuoteModule")],
}
ACCEPTED = [
    ("Noctium/Frontend.lean", "Noctium.Authoring"),
    ("Noctium.lean", "Noctium.Verification.A"),
    ("Noctium/Verification/A.lean", "Noctium.Verification.B"),
    ("Noctium/Verification/A.lean", IMPACT),
    ("Noctium/Cli.lean", "Noctium.Verification"),
    ("Noctium/Compiler.lean", IMPACT),
    ("Noctium/Backend/A.lean", "Noctium.Semantics"),
    ("Noctium/Authoring.lean", "Noctium.Frontend.Core"),
    ("examples/A.lean", "Noctium"),
    ("proofs/A.lean", "examples.A"),
    ("tests/A.lean", "Noctium.Compiler"),
]
PLACES = {
    "Base": "Noctium/Field.lean",
    "IR": "Noctium/Types/Values.lean",
    "Semantics": "Noctium/Passes.lean",
    "Helpers": "Noctium/Helpers/Wire.lean",
    "Backend": "Noctium/Backend/Zkir.lean",
    "Witness": "Noctium/Witness/Ledger.lean",
    "Authoring": "Noctium/Authoring.lean",
    "Frontend": "Noctium/Frontend/Core.lean",
    "Compiler": "Noctium/Compiler.lean",
    "Verification": "Noctium/Verification/A.lean",
    "audit": "Noctium/Verification.lean",
    "root": "Noctium.lean",
    "proofs": "proofs/A.lean",
    "tests": "tests/A.lean",
    "examples": "examples/A.lean",
    "scripts": "scripts/A.lean",
}
OUTSIDE = "proofs tests examples scripts"
REFUSED_AREAS = {
    "Base": f"Verification {OUTSIDE}",
    "IR": f"Semantics Backend Verification {OUTSIDE}",
    "Semantics": f"Backend Verification {OUTSIDE}",
    "Helpers": f"Backend Verification {OUTSIDE}",
    "Backend": f"Helpers Witness Authoring Frontend Compiler Verification root {OUTSIDE}",
    "Witness": f"Backend Verification {OUTSIDE}",
    "Authoring": f"Backend Verification {OUTSIDE}",
    "Frontend": f"Backend Authoring Verification {OUTSIDE}",
    "Compiler": f"Verification {OUTSIDE}",
    "Verification": f"Witness Authoring Frontend Compiler root {OUTSIDE}",
    "audit": f"Verification {OUTSIDE}",
    "root": OUTSIDE,
    "examples": "proofs tests scripts",
}


def git(root: Path, *words: str) -> None:
    """Run Git with an identity that belongs to nobody."""
    identity = ["-c", "user.name=a", "-c", "user.email=a@example.invalid"]
    subprocess.run(["git", *identity, *words], cwd=root, check=True, capture_output=True)


class LeanCoupling(unittest.TestCase):
    """Each wrong import, stale exception and new route to a private name is refused."""

    def setUp(self):
        directory = tempfile.TemporaryDirectory()
        self.addCleanup(directory.cleanup)
        self.root = Path(directory.name)
        self.known = self.root / CHECK["KNOWN"]
        self.known.parent.mkdir(parents=True)
        self.known.write_text("{}")
        shared = CHECK["report"].__globals__
        self.addCleanup(shared.__setitem__, "ROOT", ROOT)
        shared["ROOT"] = self.root

    def write(self, name: str, text: str) -> None:
        path = self.root / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(text)

    def excuse(self, exceptions: dict[str, list[str]]) -> None:
        self.write(CHECK["EXCEPTIONS"], json.dumps(exceptions))

    def hits(self, sources: dict[str, str]) -> list[tuple]:
        for name, text in sources.items():
            self.write(name, text)
        found = CHECK["coupling_hits"](self.root, sorted(sources))
        return [(hit.rule, hit.path, hit.line, hit.text) for hit in found]

    def test_each_direction_refuses_its_imports(self):
        for direction, pairs in REFUSED.items():
            for source, target in pairs:
                with self.subTest(direction, source=source, target=target):
                    found = self.hits({source: f"import Lean\nimport {target}\n"})
                    self.assertEqual([hit[:3] for hit in found], [(WRONG, source, 2)])
                    self.assertIn(f"import {target}: ", found[0][3])

    def test_every_area_against_every_area(self):
        for source, path in PLACES.items():
            for target, other in PLACES.items():
                module = other.removesuffix(".lean").replace("/", ".")
                expected = [WRONG] if target in REFUSED_AREAS.get(source, "").split() else []
                if source == "proofs" and target in ("tests", "scripts"):
                    expected = [TEST_IMPORT]
                with self.subTest(source=source, target=target):
                    found = self.hits({path: f"import {module}\n"})
                    self.assertEqual([hit[0] for hit in found], expected)

    def test_every_owner_places_its_module_and_its_folder(self):
        for area, owners in COUPLING["AREAS"].items():
            for owner in owners:
                for module in (owner, f"{owner}.A"):
                    with self.subTest(module):
                        place = "audit" if module == "Noctium.Verification" else area
                        self.assertEqual(COUPLING["area"](module), place)
                self.assertIsNone(COUPLING["area"](f"{owner}A"))

    def test_each_named_exception_is_needed_and_excuses_only_itself(self):
        listed = json.loads((ROOT / CHECK["EXCEPTIONS"]).read_text())
        texts = {path: (ROOT / path).read_text() for path in listed}
        self.excuse(listed)
        self.assertEqual([hit for hit in self.hits(texts) if hit[0] in (WRONG, STALE)], [])
        for path, modules in listed.items():
            for module in modules:
                rest = [name for name in modules if name != module]
                for changed, expected in (
                    (rest, [WRONG]),
                    ([*rest, f"{module}A"], [WRONG, STALE]),
                    ([*modules, f"{module}A"], [STALE]),
                ):
                    with self.subTest(path, module=module, changed=changed):
                        self.excuse(listed | {path: changed})
                        found = [hit[0] for hit in self.hits(texts) if hit[0] in (WRONG, STALE)]
                        self.assertEqual(found, expected)

    def test_each_listed_count_is_exact(self):
        listed = json.loads((ROOT / CHECK["KNOWN"]).read_text())
        rows = [
            (path, rule, rules[rule])
            for path, rules in listed.items()
            for rule in (TEST_IMPORT, PRIVATE)
            if rule in rules
        ]
        files = [path for path in CHECK["source_files"](ROOT) if path.endswith(".lean")]
        found = CHECK["counted"](CHECK["coupling_hits"](ROOT, files))
        known = {path: {} for path, _, _ in rows}
        for path, rule, count in rows:
            known[path][rule] = count
        self.assertEqual(CHECK["changes"](found, known), ([], []))
        for path, rule, count in rows:
            for wrong in (count - 1, count + 1, 0):
                altered = known | {path: known[path] | {rule: wrong}}
                grown, shrunk = CHECK["changes"](found, altered)
                row = [(path, rule, count, wrong)]
                self.assertEqual((grown, shrunk), (row, []) if wrong < count else ([], row))

    def test_imports_with_the_direction_pass(self):
        for source, target in ACCEPTED:
            with self.subTest(source=source, target=target):
                self.assertEqual(self.hits({source: f"import {target}\n"}), [])

    def test_the_header_is_read_as_lean_reads_it(self):
        for text, line in (
            (f"/- a -/ import Lean import {IMPACT}\n", 1),
            (f"/-! a\nimport Lean -/\nimport Lean -- a\nimport\n  {IMPACT}\n", 5),
            (f"module\nprelude\npublic meta import {IMPACT}\n", 3),
            ("import «Noctium».Backend.«Impact»\n", 1),
        ):
            with self.subTest(text):
                self.assertEqual(
                    [hit[:3] for hit in self.hits({CORE: text})], [(WRONG, CORE, line)]
                )
        for text in (
            f"-- import {IMPACT}\nimport Lean\n",
            f'import Lean\ndef a := "\nimport {IMPACT}\n"\n',
            f"import Lean\n/-\nimport {IMPACT}\n-/\n",
            f"import {IMPACT}Tools\n".replace("Backend", "Helpers"),
        ):
            with self.subTest(text):
                self.assertEqual(self.hits({CORE: text}), [])

    def test_an_exception_excuses_one_import_and_no_other(self):
        self.excuse({CORE: [IMPACT]})
        self.assertEqual(self.hits({CORE: f"import {IMPACT}\n"}), [])
        found = self.hits({CORE: f"import {IMPACT}\nimport Noctium.Backend.Zkir\n"})
        self.assertEqual([hit[:3] for hit in found], [(WRONG, CORE, 2)])
        found = self.hits({CORE: "import Noctium.Backend.Zkir\n"})
        self.assertEqual([hit[0] for hit in found], [WRONG, STALE])

    def test_a_stale_exception_fails(self):
        for exceptions in ({CORE: [IMPACT]}, {"Noctium/Gone.lean": [IMPACT]}, {CORE: ["Lean"]}):
            with self.subTest(exceptions):
                self.excuse(exceptions)
                ((path, modules),) = exceptions.items()
                self.assertEqual(
                    self.hits({CORE: "import Lean\n"}),
                    [(STALE, CHECK["EXCEPTIONS"], 1, f"{path} -> {modules[0]}")],
                )

    def test_a_module_without_an_area_fails(self):
        for path in ("Noctium/New.lean", "Noctium/New/A.lean", "Noctium/IRTools.lean"):
            with self.subTest(path):
                self.assertEqual([hit[0] for hit in self.hits({path: ""})], [UNPLACED])

    def test_a_proof_on_top_of_a_test_or_script_counts(self):
        text = "import tests.A\nimport scripts.proofs.A\nimport proofs.B\n"
        self.assertEqual(
            self.hits({"proofs/A.lean": text}),
            [
                (TEST_IMPORT, "proofs/A.lean", 1, "import tests.A"),
                (TEST_IMPORT, "proofs/A.lean", 2, "import scripts.proofs.A"),
            ],
        )

    def test_a_new_route_to_a_private_name_counts(self):
        for text in (
            "def a := mkPrivateNameCore `Noctium.IR `a\n",
            "def a (env : Lean.Environment) := Lean.mkPrivateName env `a\n",
            "def a := names.find? (privateToUserName? · == some `a)\n",
            "open_things in\n#eval openPrivate `Noctium.IR `Noctium #[]\n",
            "def a := env.constants.toList\n",
            "import all Noctium.IR\n",
            "def a := _private.Noctium\n",
        ):
            with self.subTest(text):
                self.assertEqual([hit[0] for hit in self.hits({"proofs/A.lean": text})], [PRIVATE])

    def test_words_that_open_nothing_do_not_count(self):
        for path, text in (
            ("proofs/A.lean", '-- mkPrivateNameCore\ndef a := "mkPrivateNameCore"\n'),
            ("proofs/A.lean", 'def a := s!"{privateToUserName b}"\n'),
            ("proofs/A.lean", "theorem a_private : mkPrivateName' = constants := b\n"),
            ("scripts/A.lean", "def a := env.constants.map₂\n"),
        ):
            with self.subTest(text):
                self.assertEqual(self.hits({path: text}), [])

    def test_each_name_that_a_command_opens_counts_once(self):
        user = (
            "open_deep first second\n  third.inner\n\n"
            "theorem a : deep% first = deep% first := by\n  exact deep%   «odd name»\n"
            '-- open_deep hidden\nexample := "deep% hidden"\nexample := other.deep% hidden\n'
        )
        found = self.hits({"proofs/Opener.lean": OPENER, "proofs/User.lean": user})
        self.assertEqual(
            sorted(hit[2:] for hit in found if hit[1] == "proofs/User.lean"),
            [
                (1, "open_deep first"),
                (1, "open_deep second"),
                (1, "open_deep third.inner"),
                (4, "deep% first"),
                (5, "deep% «odd name»"),
            ],
        )

    def test_a_local_command_counts_in_its_own_file_only(self):
        use = "\ntheorem a : b := by\n  unfold_deep\n"
        found = self.hits({"proofs/Opener.lean": OPENER + use, "proofs/User.lean": use})
        self.assertEqual({hit[1] for hit in found}, {"proofs/Opener.lean"})
        self.assertEqual([hit[3] for hit in found].count("unfold_deep"), 1)

    def test_a_listed_file_that_grows_fails(self):
        self.write("proofs/Opener.lean", OPENER)
        for rule, text, more in (
            (PRIVATE, "open_deep first\n", "open_deep second\n"),
            (TEST_IMPORT, "import tests.A\n", "import tests.B\n"),
        ):
            known = {"proofs/Opener.lean": {PRIVATE: 3}, "proofs/A.lean": {rule: 1}}
            for body, start in (
                (text, None),
                (text + more, f"proofs/A.lean: {rule} 2, known 1. "),
                ("", f"proofs/A.lean: {rule} 0, known 1"),
            ):
                with self.subTest(rule, body=body):
                    self.write("proofs/A.lean", body)
                    self.known.write_text(json.dumps(known))
                    files = ["proofs/A.lean", "proofs/Opener.lean"]
                    lines = CHECK["report"](CHECK["source_hits"](self.root, files), False)
                    self.assertEqual(lines[0][: len(start or "")] if lines else None, start)

    def raised(self, known: dict[str, dict[str, int]], divided: dict | None = None) -> str:
        self.known.write_text(json.dumps(known))
        self.write(CHECK["DIVIDED"], json.dumps(divided or {}))
        return "\n".join(CHECK["raised"](self.root, "main"))

    def commit(self, known: dict[str, dict[str, int]]) -> None:
        for name in (CHECK["CHECK"], "scripts/code_rules/source_size.py"):
            self.write(name, (ROOT / name).read_text())
        self.excuse({CORE: [IMPACT]})
        self.known.write_text(json.dumps(known))
        git(self.root, "init", "-b", "main")
        git(self.root, "add", ".")
        git(self.root, "commit", "-m", "a")

    def test_a_listed_file_may_not_grow_past_the_merge_base(self):
        before = {"proofs/A.lean": {PRIVATE: 4, TEST_IMPORT: 3}, "proofs/B.lean": {PRIVATE: 2}}
        self.commit(before)
        self.assertEqual(self.raised(before), "")
        self.assertEqual(self.raised({"proofs/A.lean": {PRIVATE: 1}}), "")
        for path, rules in before.items():
            for rule, count in rules.items():
                other = {name: {key: 1 for key in row} for name, row in before.items()}
                with self.subTest(path, rule=rule):
                    self.assertIn(
                        f"{path}: {rule} listed at {count + 1}, {count} at the merge base.",
                        self.raised(other | {path: other[path] | {rule: count + 1}}),
                    )

    def test_a_new_file_may_not_join_a_count_while_another_shrinks(self):
        self.commit(
            {"proofs/A.lean": {PRIVATE: 4, TEST_IMPORT: 3}, "proofs/B.lean": {"comment": 9}}
        )
        for rule in (PRIVATE, TEST_IMPORT):
            for path in ("proofs/B.lean", "proofs/C.lean"):
                with self.subTest(rule, path=path):
                    self.assertIn(f"{path}: a new file may not", self.raised({path: {rule: 1}}))

    def test_a_new_rule_total_is_compared_with_the_real_script(self):
        self.commit({"proofs/A.lean": {PRIVATE: 4}})
        for rule in RULES:
            with self.subTest(rule):
                known = {"proofs/A.lean": {PRIVATE: 4}, "proofs/C.lean": {rule: 5}}
                self.assertIn(f"known-hits.json: {rule} ", self.raised(known))

    def test_named_parts_may_share_the_count_of_the_divided_file(self):
        self.commit({"proofs/A.lean": {PRIVATE: 4}})
        parts = {"proofs/A.lean": ["proofs/A/One.lean", "proofs/A/Two.lean"]}
        one, two = ({name: {PRIVATE: 2}} for name in parts["proofs/A.lean"])
        self.assertEqual(self.raised(one | two, parts), "")
        self.assertIn(
            "proofs/A.lean: private-reach listed at 5, 4",
            self.raised(one | two | {"proofs/A.lean": {PRIVATE: 1}}, parts),
        )
        self.assertIn("a new file may not", self.raised(one, {"proofs/Gone.lean": [*one]}))

    def test_a_new_exception_fails_at_the_merge_base(self):
        self.commit({})
        for exceptions in ({CORE: ["Noctium.Backend.Zkir"]}, {"Noctium/IR.lean": [IMPACT]}):
            with self.subTest(exceptions):
                self.excuse(exceptions)
                self.assertIn("is new since the merge base", self.raised({}))
        self.excuse({})
        self.assertEqual(self.raised({}), "")

    def test_no_wrong_import_is_a_known_hit(self):
        listed = json.loads((ROOT / CHECK["KNOWN"]).read_text())
        for rule in (WRONG, STALE, UNPLACED):
            self.assertFalse([path for path, rules in listed.items() if rule in rules], rule)


if __name__ == "__main__":
    unittest.main()
