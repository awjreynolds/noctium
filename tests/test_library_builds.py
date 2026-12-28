"""Check in a small Lean package that two programs never read an outdated library module."""
from contextlib import redirect_stderr
import json
import os
from pathlib import Path
import re
import runpy
import subprocess
import tempfile
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
COMPOSITIONS = runpy.run_path(str(ROOT / "scripts/check-compositions.py"))["derive"]
ESCROW = runpy.run_path(
    str(ROOT / "scripts/proofs/replay-eligibility-escrow-source-audit.py"))["export"]


class EncodingBuildTests(unittest.TestCase):
    def test_composite_imports_built_before_encoding(self):
        workflow = (ROOT / ".github/workflows/ci.yml").read_text().replace("\\\n", " ")
        steps = workflow.split("name: Build the POC compiler", 1)[1].split(
            "lake env lean --run tests/CompositeValues.lean", 1)[0]
        targets = re.findall(r"lake build (.*)", steps)
        pending = ["NoctiumMain" if word == "noctium" else word
                   for line in targets for word in line.split() if word.startswith(("Noctium", "noctium"))]
        built = set()

        def imports(path):
            return re.findall(r"^(?:public )?import (Noctium[\w.]*)", path.read_text(), re.M)

        while pending:
            name = pending.pop()
            if name not in built:
                built.add(name)
                pending.extend(imports(ROOT / (name.replace(".", "/") + ".lean")))
        self.assertEqual(set(imports(ROOT / "tests/CompositeValues.lean")) - built, set())


class LibraryBuildTests(unittest.TestCase):
    def setUp(self):
        self.enterContext(patch.dict(os.environ, LAKE_ARTIFACT_CACHE="false"))
        self.root = Path(self.enterContext(tempfile.TemporaryDirectory())).resolve()
        self.log = self.enterContext((self.root / "log").open("w+"))
        self.enterContext(redirect_stderr(self.log))
        self.write("lean-toolchain", (ROOT / "lean-toolchain").read_text())
        self.write("lakefile.lean",
                   "import Lake\nopen Lake DSL\npackage library\nlean_lib Noctium\n")

    def write(self, path, text):
        (self.root / path).parent.mkdir(parents=True, exist_ok=True)
        (self.root / path).write_text(text)

    def build(self, *modules):
        subprocess.run(["lake", "build", *modules], cwd=self.root, check=True, capture_output=True)

    def answer(self, value):
        self.write("Noctium/Answer.lean", f"def Noctium.answer : Nat := {value}\n")

    def compositions(self):
        with patch.dict(COMPOSITIONS.__globals__, ROOT=self.root):
            return COMPOSITIONS()

    def write_escrow(self):
        self.write("Noctium/Frontend.lean",
                   "structure Noctium.Contract where\n  name : String\n"
                   "structure Noctium.Entrypoint where\n  name : String\n")
        self.write("Noctium/Verification.lean",
                   "def Noctium.Verification.FunctionalObligation := True\n"
                   "def Noctium.Verification.PrivacyObligation := True\n")
        self.write("Noctium/Verification/SourceEffects.lean", "import Noctium.Answer\n")
        self.write("examples/EligibilityEscrow.lean", "import Noctium.Frontend\n")
        self.write("proofs/EligibilityEscrow.lean",
                   "import examples.EligibilityEscrow\nimport Noctium.Verification.SourceEffects\n")
        self.write("proofs/EligibilityEscrowVerification.lean",
                   "import proofs.EligibilityEscrow\nimport Noctium.Verification\n"
                   "namespace Noctium.EligibilityEscrowVerification\n"
                   "def policy := answer\n"
                   "theorem functional : Verification.FunctionalObligation := trivial\n"
                   "theorem privacy : Verification.PrivacyObligation := trivial\n")

    def escrow(self, name):
        with patch.dict(ESCROW.__globals__, ROOT=self.root):
            ESCROW(self.root / name, dict(os.environ))
        lines = (self.root / name / "model.ndjson").read_text().splitlines()
        return {json.loads(line).get("natVal") for line in lines}

    def test_the_composition_check_rebuilds_what_its_producer_imports(self):
        self.write("tests/CompositionInventory.lean",
                   "import Noctium.Answer\n"
                   "def main : IO Unit := IO.println s!\"{Noctium.answer}\"\n")
        self.answer(41)
        self.build("Noctium.Answer")
        self.answer(42)
        self.assertEqual(self.compositions(), "42\n")

    def test_the_composition_check_stops_when_a_module_does_not_build(self):
        self.write("tests/CompositionInventory.lean",
                   "import Noctium.Answer\ndef main : IO Unit := IO.println \"old\"\n")
        self.answer(41)
        self.build("Noctium.Answer")
        self.answer("wrong")
        with self.assertRaisesRegex(ValueError, "do not build"):
            self.compositions()

    def test_the_escrow_export_rebuilds_what_its_files_import(self):
        self.write_escrow()
        self.answer(41)
        self.build("Noctium.Frontend", "Noctium.Verification", "Noctium.Verification.SourceEffects")
        self.answer(42)
        values = self.escrow("export")
        self.assertIn("42", values)
        self.assertNotIn("41", values)

    def test_the_escrow_export_stops_when_a_module_does_not_build(self):
        self.write_escrow()
        self.answer(41)
        self.build("Noctium.Frontend", "Noctium.Verification", "Noctium.Verification.SourceEffects")
        self.answer("wrong")
        with self.assertRaisesRegex(RuntimeError, "do not build"):
            self.escrow("export")
        self.assertFalse((self.root / "export").exists())


if __name__ == "__main__":
    unittest.main()
