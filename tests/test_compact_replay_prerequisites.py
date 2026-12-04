"""Check selected Compact receipt recipes without running their commands."""

import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest


ROOT = Path(__file__).resolve().parents[1]
SCRIPT = ROOT / "scripts/check-compact-replay-prerequisites.py"
CURVE = ROOT / "runtime/tests/fixtures/curve25519-typed-admission/receipt.json"
JUBJUB = ROOT / "runtime/tests/fixtures/jubjub-scalar-typed-admission/receipt.json"
SCRATCH = ROOT / "build/experiments"


def run(*paths: Path) -> subprocess.CompletedProcess[str]:
    return subprocess.run(
        [sys.executable, str(SCRIPT), *(str(path) for path in paths)],
        cwd=ROOT, capture_output=True, text=True, check=False,
    )


class ReplayPrerequisiteTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        SCRATCH.mkdir(parents=True, exist_ok=True)

    def test_canonical_explicit_and_self_building_controls(self) -> None:
        result = run(CURVE, JUBJUB)
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertIn("9 commands; direct fixture after prebuild", result.stdout)
        self.assertIn("8 commands; self-building compile", result.stdout)

    def test_missing_and_late_prebuild_report_first_direct_index(self) -> None:
        original = json.loads(CURVE.read_text())
        for late in (False, True):
            with self.subTest(late=late), tempfile.TemporaryDirectory(dir=SCRATCH) as directory:
                copied = json.loads(json.dumps(original))
                build = copied["replay"].pop(4)
                self.assertTrue(build.startswith("lake build "))
                if late:
                    copied["replay"].insert(5, build)
                path = Path(directory) / "curve-copy.json"
                path.write_text(json.dumps(copied))
                result = run(path)
                self.assertEqual(result.returncode, 1)
                self.assertIn(f"{path}:/replay/4:", result.stderr)
                self.assertIn("needs an earlier lake build", result.stderr)
                self.assertEqual(result.stdout, "")

    def test_unsupported_command_is_reported_and_never_executed(self) -> None:
        with tempfile.TemporaryDirectory(dir=SCRATCH) as directory:
            marker = Path(directory) / "executed"
            copied = json.loads(CURVE.read_text())
            copied["replay"].insert(0, f"touch {marker}")
            path = Path(directory) / "curve-copy.json"
            path.write_text(json.dumps(copied))
            result = run(path)
            self.assertEqual(result.returncode, 1)
            self.assertIn(f"{path}:/replay/0: unsupported command layout", result.stderr)
            self.assertFalse(marker.exists())
            self.assertEqual(result.stdout, "")

    def test_invalid_replay_shapes_report_location(self) -> None:
        for replay, location in (({}, "/replay:"), ([1], "/replay/0:")):
            with self.subTest(replay=replay), tempfile.TemporaryDirectory(dir=SCRATCH) as directory:
                path = Path(directory) / "bad.json"
                path.write_text(json.dumps({"replay": replay}))
                result = run(path)
                self.assertEqual(result.returncode, 1)
                self.assertIn(f"{path}:{location}", result.stderr)
                self.assertEqual(result.stdout, "")

    def test_self_building_command_must_precede_direct_fixture(self) -> None:
        with tempfile.TemporaryDirectory(dir=SCRATCH) as directory:
            copied = json.loads(JUBJUB.read_text())
            copied["replay"][5] = (
                "lake env lean --run NoctiumMain.lean compile "
                "tests/modules/JubjubGenericIdentity.lean --emit ledger"
            )
            path = Path(directory) / "jubjub-copy.json"
            path.write_text(json.dumps(copied))
            result = run(path)
            self.assertEqual(result.returncode, 1)
            self.assertIn(f"{path}:/replay/5:", result.stderr)
            self.assertIn("needs an earlier lake build", result.stderr)


if __name__ == "__main__":
    unittest.main()
