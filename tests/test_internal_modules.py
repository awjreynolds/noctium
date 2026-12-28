"""Check that only a folder and its listed users reach the internal modules of the folder.

uv run --project scripts/code_rules python -B tests/test_internal_modules.py
"""

from __future__ import annotations

import json
from pathlib import Path
import runpy
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
CHECK = runpy.run_path(str(ROOT / "scripts/check-code-rules.py"))
LISTED = "scripts/code_rules/internal-modules.json"
FOLDER = {"Noctium.Core": {"namespace": "Noctium.Core.Internal", "users": []}}
PARTS = {
    "Noctium/Core.lean": "import Noctium.Core.Row\nopen Noctium.Core.Internal (emit)\n",
    "Noctium/Core/Row.lean": "namespace Noctium\ndef Core.Internal.emit := 1\n",
    "Noctium/Core/Pass.lean": "import Noctium.Core.Row\nopen Core.Internal\n",
}


class InternalModules(unittest.TestCase):
    """Each reach from outside and each useless entry is refused."""

    def found(self, sources: dict[str, str], listed: dict | None = None) -> list[tuple]:
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            (root / LISTED).parent.mkdir(parents=True)
            (root / LISTED).write_text(json.dumps(FOLDER if listed is None else listed))
            for name, text in sources.items():
                (root / name).parent.mkdir(parents=True, exist_ok=True)
                (root / name).write_text(text)
            hits = CHECK["source_hits"](root, sorted(sources))
        return [
            (hit.rule, hit.path, hit.line, hit.text)
            for hit in hits
            if hit.rule in ("internal-reach", "stale-internal-user")
        ]

    def test_the_folder_and_its_front_may_use_the_parts(self):
        self.assertEqual(self.found(PARTS), [])

    def test_an_import_from_outside_is_refused(self):
        for line in (
            "import Noctium.Core.Row",
            "import  Noctium.Core.Row",
            "public import Noctium.Core.Row",
            "import all Noctium.Core.Row",
        ):
            with self.subTest(line):
                self.assertEqual(
                    self.found({**PARTS, "proofs/A.lean": f"import Lean\n{line}\n"}),
                    [("internal-reach", "proofs/A.lean", 2, "import Noctium.Core.Row")],
                )

    def test_a_name_from_outside_is_refused_without_an_import_of_the_part(self):
        for use in ("open Noctium.Core.Internal", "#check Core.Internal.emit", "open Core Internal"):
            with self.subTest(use):
                found = self.found({**PARTS, "tests/A.lean": f"import Noctium.Core\n{use}\n"})
                self.assertEqual([hit[:3] for hit in found], [("internal-reach", "tests/A.lean", 2)])

    def test_an_internal_namespace_must_be_listed(self):
        found = self.found({**PARTS, "Noctium/IR.lean": "def IR.Internal.a := 1\n"})
        self.assertEqual(found, [("internal-reach", "Noctium/IR.lean", 1, "IR.Internal")])

    def test_a_folder_may_not_use_the_internals_of_another(self):
        other = {"Noctium.IR": {"namespace": "Noctium.IR.Internal", "users": []}}
        sources = {
            **PARTS,
            "Noctium/IR.lean": "import Noctium.IR.Term\n",
            "Noctium/IR/Term.lean": "open Noctium.Core.Internal\n",
        }
        found = self.found(sources, {**FOLDER, **other})
        self.assertEqual([hit[:2] for hit in found], [("internal-reach", "Noctium/IR/Term.lean")])

    def test_a_listed_user_passes_and_a_useless_one_fails(self):
        listed = {"Noctium.Core": {**FOLDER["Noctium.Core"], "users": ["proofs.A"]}}
        user = {**PARTS, "proofs/A.lean": "import Noctium.Core\nopen Noctium.Core.Internal (emit)\n"}
        self.assertEqual(self.found(user, listed), [])
        idle = {**PARTS, "proofs/A.lean": "import Noctium.Core\n"}
        self.assertEqual(
            self.found(idle, listed),
            [("stale-internal-user", LISTED, 1, "proofs.A uses nothing internal of Noctium.Core")],
        )

    def test_a_listed_folder_must_exist(self):
        found = self.found({"Noctium/IR.lean": "def a := 1\n"})
        self.assertEqual(found, [("stale-internal-user", LISTED, 1, "Noctium.Core is no module")])

    def test_comments_strings_and_longer_words_are_no_reach(self):
        text = (
            "/-\nimport Noctium.Core.Row\nCore.Internal\n-/\n"
            'def a := "Core.Internal"\ndef InternalName := 1\nimport Noctium.CoreRow\n'
        )
        self.assertEqual(self.found({**PARTS, "proofs/A.lean": text}), [])

    def test_a_namespace_without_internal_is_refused(self):
        listed = {"Noctium.Core": {"namespace": "Noctium.Core", "users": []}}
        with self.assertRaisesRegex(Exception, "a namespace that ends in .Internal"):
            self.found(PARTS, listed)


if __name__ == "__main__":
    unittest.main()
