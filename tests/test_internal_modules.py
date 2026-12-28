"""Check that only a folder and its listed users reach the internal modules of the folder.

uv run --project scripts/code_rules python -B tests/test_internal_modules.py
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
        for name in (
            "Internal",
            "Core.Internal",
            "_root_.Noctium.Core.Internal",
            "Core.«Internal»",
        ):
            with self.subTest(name):
                part = {"Noctium/Core/Pass.lean": f"open Noctium.Core\nopen {name}\n"}
                self.assertEqual(self.found({**PARTS, **part}), [])

    def test_an_import_from_outside_is_refused(self):
        for line in (
            "import Noctium.Core.Row",
            "import  Noctium.Core.Row",
            "public import Noctium.Core.Row",
            "import all Noctium.Core.Row",
            "import Lean.Data.Json import Noctium.Core.Row",
            "import Noctium.«Core».Row",
        ):
            with self.subTest(line):
                self.assertEqual(
                    self.found({**PARTS, "proofs/A.lean": f"import Lean\n{line}\n"}),
                    [("internal-reach", "proofs/A.lean", 2, "import Noctium.Core.Row")],
                )

    def test_a_name_from_outside_is_refused_without_an_import_of_the_part(self):
        for use in (
            "open Noctium.Core.Internal",
            "#check Core.Internal.emit",
            "open Core Internal",
            "open Noctium.Core.«Internal»",
        ):
            with self.subTest(use):
                found = self.found({**PARTS, "tests/A.lean": f"import Noctium.Core\n{use}\n"})
                self.assertEqual(
                    [hit[:3] for hit in found], [("internal-reach", "tests/A.lean", 2)]
                )

    def test_the_folder_may_not_export_its_internal_names(self):
        for line in (
            "export Internal (emit)",
            "export Noctium.Core.Internal (emit)",
            "export Noctium.Core (Internal.emit)",
            "export Noctium.Core (row Internal.emit)",
            "export Noctium.Core (row\n  «Internal».emit last)",
            "export Noctium (row Core.Internal.emit last)",
            "export Noctium.«Core».«Internal» (emit)",
        ):
            with self.subTest(line):
                found = self.found(
                    {**PARTS, "Noctium/Core/Row.lean": f"namespace Noctium.Other\n{line}\n"}
                )
                self.assertEqual(
                    [hit[:3] for hit in found], [("internal-reach", "Noctium/Core/Row.lean", 2)]
                )

    def test_the_folder_of_the_lowering_is_guarded(self):
        listed = json.loads((ROOT / LISTED).read_text())
        front, part = "Noctium/Backend/Zkir.lean", "Noctium/Backend/Zkir/Bytes.lean"
        helper = "namespace Noctium.Backend.Zkir.Internal\ndef packBytes := 1\n"
        users = listed["Noctium.Backend.Zkir"]["users"]
        reach = "import Noctium.Backend.Zkir\nopen Noctium.Backend.Zkir.Internal (packBytes)\n"
        sources = {f"{user.replace('.', '/')}.lean": reach for user in users}
        sources |= {front: "import Noctium.Backend.Zkir.Bytes\n", part: helper}
        self.assertGreater(len(users), 1)
        self.assertEqual(self.found(sources, listed), [])
        outside = "Noctium/Verification/Unlisted.lean"
        self.assertNotIn("Noctium.Verification.Unlisted", users)
        added = json.loads(json.dumps(listed))
        added["Noctium.Backend.Zkir"]["users"].append("Noctium.Verification.Unlisted")
        for text in (
            "import Noctium.Backend.Zkir.Bytes\n",
            "import Noctium.Backend.Zkir open Noctium.Backend.Zkir.Internal (packBytes)\n",
            "import Noctium.Backend.Zkir open Noctium Backend.Zkir example := Internal.packBytes\n",
        ):
            with self.subTest(text):
                found = self.found({**sources, outside: text}, listed)
                self.assertEqual([hit[:2] for hit in found], [("internal-reach", outside)])
                self.assertEqual(self.found({**sources, outside: text}, added), [])

    def test_every_listed_user_of_this_checkout_exists_and_reaches_in(self):
        listed = json.loads((ROOT / LISTED).read_text())
        names = {user for entry in listed.values() for user in entry["users"]} | {*listed}
        files = sorted(f"{name.replace('.', '/')}.lean" for name in names)
        hits = CHECK["internal_hits"](ROOT, files)
        self.assertEqual([hit for hit in hits if hit.rule == "stale-internal-user"], [])

    def test_the_users_of_a_divided_folder_may_only_shrink(self):
        def entry(*users: str) -> dict:
            return {"Noctium.Core": {"namespace": "Noctium.Core.Internal", "users": [*users]}}

        for parts, now, expected in (
            (True, entry("proofs.A"), ""),
            (True, entry(), ""),
            (True, entry("proofs.A", "proofs.B"), "proofs.B is a new user of Noctium.Core"),
            (True, entry("proofs.B"), "proofs.B is a new user of Noctium.Core"),
            (True, {}, "Noctium.Core still has internal modules"),
            (False, entry("proofs.A", "proofs.B"), ""),
        ):
            with self.subTest(parts=parts, now=now), tempfile.TemporaryDirectory() as directory:
                root = Path(directory)
                names = PARTS if parts else ["Noctium/Core.lean"]
                texts = {name: PARTS[name] for name in names}
                texts |= {LISTED: json.dumps(entry("proofs.A")), CHECK["KNOWN"]: "{}"}
                texts[CHECK["CHECK"]] = (ROOT / CHECK["CHECK"]).read_text()
                for name, text in texts.items():
                    (root / name).parent.mkdir(parents=True, exist_ok=True)
                    (root / name).write_text(text)
                who = ["-c", "user.name=a", "-c", "user.email=a@example.invalid"]
                for words in (["init", "-qb", "main"], ["add", "."], ["commit", "-qm", "a"]):
                    subprocess.run(["git", *who, *words], cwd=root, check=True)
                (root / LISTED).write_text(json.dumps(now))
                problems = "\n".join(CHECK["raised"](root, "main"))
                self.assertIn(expected, problems)
                self.assertEqual(bool(problems), bool(expected))

    def test_an_internal_namespace_must_be_listed(self):
        found = self.found({**PARTS, "Noctium/IR.lean": "def IR.Internal.a := 1\n"})
        self.assertEqual(found, [("internal-reach", "Noctium/IR.lean", 1, "IR.Internal")])

    def test_a_folder_may_not_use_the_internals_of_another(self):
        other = {"Noctium.IR": {"namespace": "Noctium.IR.Internal", "users": []}}
        sources = {
            **PARTS,
            "Noctium/IR.lean": "import Noctium.IR.Term\n",
        }
        for name in ("Noctium.Core.Internal", "Core.«Internal»", "«Noctium».«Core».«Internal»"):
            with self.subTest(name):
                term = {"Noctium/IR/Term.lean": f"open {name}\n"}
                found = self.found({**sources, **term}, {**FOLDER, **other})
                self.assertEqual([hit[1] for hit in found], ["Noctium/IR/Term.lean"])

    def test_a_listed_user_passes_and_a_useless_one_fails(self):
        listed = {"Noctium.Core": {**FOLDER["Noctium.Core"], "users": ["proofs.A"]}}
        user = {
            **PARTS,
            "proofs/A.lean": "import Noctium.Core\nopen Noctium.Core.Internal (emit)\n",
        }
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
