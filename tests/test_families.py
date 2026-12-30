"""Check that no file of an expression family imports another family.

uv run --project scripts/code_rules python -B tests/test_families.py
"""

from __future__ import annotations

from pathlib import Path
import runpy
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
CHECK = runpy.run_path(str(ROOT / "scripts/check-code-rules.py"))
SURFACE = "Noctium.Frontend.Surface"
CORE = "Noctium.Frontend.Core.Expression"
AUTHORING = "Noctium.Authoring.Expression"
CLEAN = {
    f"{SURFACE}.Tree": [f"{SURFACE}.Number", f"{SURFACE}.Bytes"],
    f"{SURFACE}.Number": ["Noctium.Frontend.Syntax"],
    f"{SURFACE}.Bytes": ["Noctium.Frontend.Syntax"],
    f"{SURFACE}.SourceText": ["Noctium.Frontend.Syntax"],
    f"{CORE}.Shared": [f"{SURFACE}.Tree"],
    f"{CORE}.Number": [f"{CORE}.Shared", f"{SURFACE}.Number"],
    f"{CORE}.Bytes": [f"{CORE}.Shared", f"{SURFACE}.Bytes"],
    f"{AUTHORING}.Shared": ["Noctium.Frontend.Core"],
    f"{AUTHORING}.NumberJoin": [f"{AUTHORING}.Shared", f"{SURFACE}.Number"],
    f"{AUTHORING}.Number": [f"{AUTHORING}.NumberJoin", f"{SURFACE}.SourceText"],
    f"{AUTHORING}.Bytes": [f"{AUTHORING}.Shared", f"{SURFACE}.Bytes"],
    "Noctium.Authoring": [f"{SURFACE}.Tree", f"{AUTHORING}.Number", f"{AUTHORING}.Bytes"],
    "Noctium.Frontend.Core": [f"{SURFACE}.Tree", f"{CORE}.Number", f"{CORE}.Bytes"],
}


class Families(unittest.TestCase):
    """Each import between families is refused, wherever it stands."""

    def found(self, modules: dict[str, list[str]]) -> list[tuple[str, int, str]]:
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            names = {f"{module.replace('.', '/')}.lean": found for module, found in modules.items()}
            for name, found in names.items():
                (root / name).parent.mkdir(parents=True, exist_ok=True)
                (root / name).write_text("".join(f"import {target}\n" for target in found))
            hits = CHECK["family_hits"](root, sorted(names))
            return [(hit.path, hit.line, hit.text) for hit in hits]

    def test_own_family_and_shared_files_pass(self):
        self.assertEqual(self.found(CLEAN), [])

    def test_every_import_between_families_is_refused(self):
        for module in CLEAN:
            if module.rpartition(".")[0] not in (SURFACE, CORE, AUTHORING) or module.endswith("Tree"):
                continue
            own = next((name for name in ("Number", "Bytes") if f".{name}" in module), None)
            for folder in (SURFACE, CORE, AUTHORING):
                for name in {"Number", "Bytes"} - {own}:
                    with self.subTest(module=module, target=f"{folder}.{name}"):
                        added = [*CLEAN[module], f"{folder}.{name}"]
                        path = f"{module.replace('.', '/')}.lean"
                        self.assertEqual(
                            self.found({**CLEAN, module: added}),
                            [(path, len(added), f"import {folder}.{name}")],
                        )

    def test_a_file_below_a_family_or_a_shared_file_is_refused(self):
        for nested in (f"{CORE}.Bytes.Helpers", f"{SURFACE}.Number.Helpers",
                       f"{CORE}.Shared.Helpers", f"{AUTHORING}.Shared.Helpers"):
            with self.subTest(nested=nested):
                path = f"{nested.replace('.', '/')}.lean"
                text = f"{nested} lies below a family; put it beside the family"
                self.assertEqual(self.found({**CLEAN, nested: []}), [(path, 1, text)])

    def test_an_import_from_or_of_a_nested_file_is_refused(self):
        nested = f"{CORE}.Bytes.Helpers"
        path = "Noctium/Frontend/Core/Expression/Bytes/Helpers.lean"
        self.assertIn((path, 1, f"import {SURFACE}.Number"),
                      self.found({**CLEAN, nested: [f"{SURFACE}.Number"]}))
        for target in (f"{SURFACE}.Number.Helpers", f"{CORE}.Number.Helpers"):
            found = self.found({**CLEAN, f"{CORE}.Bytes": [target]})
            self.assertEqual(found, [("Noctium/Frontend/Core/Expression/Bytes.lean", 1,
                                      f"import {target}")])

    def test_a_longer_family_name_is_a_family_of_its_own(self):
        longer = {
            **CLEAN,
            f"{SURFACE}.Tree": [*CLEAN[f"{SURFACE}.Tree"], f"{SURFACE}.NumberTheory"],
            f"{SURFACE}.NumberTheory": ["Noctium.Frontend.Syntax"],
            f"{CORE}.NumberTheory": [f"{SURFACE}.NumberTheory"],
        }
        self.assertEqual(self.found(longer), [])
        found = self.found({**longer, f"{CORE}.NumberTheory": [f"{CORE}.Number"]})
        self.assertEqual([text for _, _, text in found], [f"import {CORE}.Number"])
        found = self.found({**longer, f"{CORE}.Number": [f"{CORE}.NumberTheory"]})
        self.assertEqual([text for _, _, text in found], [f"import {CORE}.NumberTheory"])

    def test_the_tree_is_refused_in_a_family(self):
        found = self.found({**CLEAN, f"{CORE}.Bytes": [f"{SURFACE}.Tree"]})
        self.assertEqual([text for _, _, text in found], [f"import {SURFACE}.Tree"])

    def test_a_pattern_over_expressions_belongs_in_a_reader(self):
        lines = {
            "  | `(nlexpr | $operand:ident) => operand": 1,
            "  | `(nlexpr| add($left, $right)) => left": 1,
            "  let `(nlexpr| $n:num) := x | return none": 1,
            "  if let `(nlexpr| $n:num) := x then n else y": 1,
            "  | `(nlexpr| two($a)) | `(nlexpr| three($a)) => a": 2,
            "  | some `(nlexpr| add($x, $y)) => x": 1,
            "  | _, `(nlexpr| add($x, $y)) => x": 1,
            "  | (`(nlexpr| one($x)), some `(nlexpr| two(\")\"))) => x": 2,
            "  let some `(nlexpr| $x:ident) := value | return none": 1,
            "  let some `(nlexpr| $x:ident) ← value | return none": 1,
            "  | `(nlexpr| map([$xs,*], fun $x:ident* => $body))\n  | `(nlexpr| one($a)) =>\n    a": 2,
            "  fun `(nlexpr| one($x)) => x": 1,
            "  value matches `(nlexpr| one($_))": 1,
            "  let made ← `(nlexpr| add($left, $right))": 0,
            "  let made := f `(nlexpr| add($left, $right))": 0,
            "  | value => do wrap (← `(nlexpr| disclose($value)))": 0,
            "  let some x := y | return ← `(nlexpr| one($x))\n  match x with\n  | z => z": 0,
            "  | `(nltype| Native) => none": 0,
        }
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            files = ["Noctium/Frontend/Core.lean", "Noctium/Frontend/Surface/Number.lean"]
            for name in files:
                (root / name).parent.mkdir(parents=True, exist_ok=True)
            for line, count in lines.items():
                with self.subTest(line=line):
                    for name in files:
                        (root / name).write_text(f"def f :=\n{line}\n")
                    found = [hit.path for hit in CHECK["walk_hits"](root, files)]
                    self.assertEqual(found, [files[0]] * count)

    def test_a_file_without_a_family_is_refused(self):
        found = self.found({**CLEAN, f"{CORE}.Helpers": []})
        self.assertEqual([path for path, _, _ in found], ["Noctium/Frontend/Core/Expression/Helpers.lean"])

    def test_the_real_check_runs_the_rule(self):
        self.assertIn("family-import", CHECK["RULES"])
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            for module, targets in {**CLEAN, f"{CORE}.Bytes": [f"{CORE}.Number"]}.items():
                path = root / f"{module.replace('.', '/')}.lean"
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_text("".join(f"import {target}\n" for target in targets))
            files = sorted(path.relative_to(root).as_posix() for path in root.rglob("*.lean"))
            rules = {hit.rule for hit in CHECK["source_hits"](root, files)}
        self.assertIn("family-import", rules)


if __name__ == "__main__":
    unittest.main()
