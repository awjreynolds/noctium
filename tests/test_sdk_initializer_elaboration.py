"""Check source and export pin enforcement without rebuilding the Lean closure."""
import json
from pathlib import Path
import runpy
import tempfile
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
CHECK = runpy.run_path(str(ROOT / "scripts/proofs/check-sdk-initializer-elaboration.py"))
RETAINED = ROOT / "docs/development/sdk-initializer-elaboration.json"


class InitializerElaboration(unittest.TestCase):
    def setUp(self):
        self.base = Path(self.enterContext(tempfile.TemporaryDirectory()))
        original = runpy.run_path(str(ROOT / "tests/pending_inputs.py"))["test_input"]
        for name, pin in CHECK["PINS"].items():
            path = self.base / name
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_bytes(original("scripts/proofs/check-sdk-initializer-elaboration.py", name, pin))
        self.enterContext(patch.dict(CHECK["replay"].__globals__, ROOT=self.base))

    def test_exact_roots(self):
        CHECK["check_inputs"](self.base)
        rows = json.loads(RETAINED.read_bytes())["evidence"]
        roots = ("run_iff", "rejection_iff", "frame_iff", "shadowing", "unrelated", "missing", "host_iff")
        self.assertEqual([row["declaration"] for row in rows],
                         ["Noctium.SDKInitializerElaboration." + name for name in roots])

    def test_source_inventory(self):
        self.assertEqual(set(CHECK["PINS"]), {
            "contracts/ConstructorPreflight.lean",
            "proofs/SDKInitializerElaboration.lean",
            "proofs/SDKInitializerPolicy.lean",
            "proofs/SDKInitializerVerification.lean",
            "proofs/SDKInitializerRelation.lean",
            "docs/development/sdk-initializer-elaboration.json",
        })

    def test_each_input_is_pinned(self):
        with tempfile.TemporaryDirectory() as directory:
            base = Path(directory)
            for name in CHECK["PINS"]:
                target = base / name
                target.parent.mkdir(parents=True, exist_ok=True)
                target.write_bytes((self.base / name).read_bytes())
            CHECK["check_inputs"](base)
            for name in CHECK["PINS"]:
                target = base / name
                original = target.read_bytes()
                target.write_bytes(original + b" ")
                with self.subTest(name=name), self.assertRaisesRegex(
                    ValueError, f"Changed observer input {target.name} "
                ):
                    CHECK["check_inputs"](base)
                target.write_bytes(original)
            CHECK["check_inputs"](base)

    def test_missing_theorem_rejected_before_export(self):
        CHECK["check_inputs"](self.base)
        with tempfile.TemporaryDirectory() as directory:
            report = json.loads(RETAINED.read_bytes())
            report["evidence"].pop()
            (Path(directory) / "report.json").write_text(json.dumps(report))
            with (
                patch("subprocess.run") as export,
                self.assertRaisesRegex(ValueError, "Changed observer input report.json"),
            ):
                CHECK["replay"](Path(directory), "leanexport")
            export.assert_not_called()


if __name__ == "__main__":
    unittest.main()
