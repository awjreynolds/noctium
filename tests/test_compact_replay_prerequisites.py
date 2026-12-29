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

    def test_complete_builds_prepare_direct_lean_commands(self) -> None:
        for builds in (
            ["lake build"],
            ["lake build noctium Noctium:shared"],
            ["lake build Noctium.Frontend Noctium.Cli Noctium.Compiler"],
            ["lake build Noctium.Cli Noctium.Compiler"],
            ["lake build Noctium Noctium.Cli"],
            ["lake build Noctium:shared", "lake build Noctium.Cli"],
        ):
            with self.subTest(builds=builds), tempfile.TemporaryDirectory(dir=SCRATCH) as directory:
                path = Path(directory) / "builds.json"
                path.write_text(json.dumps({"replay": [
                    *builds,
                    "lake env lean tests/NativeCallClaims.lean",
                    "lake env lean --run NoctiumMain.lean compile tests/NativeCallClaims.lean",
                ]}))
                result = run(path)
                self.assertEqual(result.returncode, 0, result.stderr)
                self.assertIn("direct fixture after prebuild", result.stdout)

    def test_unrelated_invented_and_incomplete_builds_fail(self) -> None:
        for build, index, reason in (
            ("lake build Noctium.Target", 0, "unsupported Lake build target 'Noctium.Target'"),
            ("lake build noctium Noctium.NotARealModule", 0, "unsupported Lake build target 'Noctium.NotARealModule'"),
            ("lake build Noctium.Frontend Noctium.Cli", 1, "needs an earlier lake build"),
            ("lake build Noctium", 1, "needs an earlier lake build"),
            ("lake build Noctium:shared", 1, "needs an earlier lake build"),
        ):
            with self.subTest(build=build), tempfile.TemporaryDirectory(dir=SCRATCH) as directory:
                path = Path(directory) / "build.json"
                path.write_text(json.dumps({"replay": [
                    build,
                    "lake env lean --run NoctiumMain.lean compile tests/NativeCallClaims.lean",
                ]}))
                result = run(path)
                self.assertEqual(result.returncode, 1)
                self.assertIn(f"{path}:/replay/{index}:", result.stderr)
                self.assertIn(reason, result.stderr)
                self.assertEqual(result.stdout, "")

    def test_plain_lean_checks_the_selected_fixture_imports(self) -> None:
        for build, fixture, missing in (
            ("Noctium.Frontend", "NativeCallClaims", None),
            ("Noctium.Cli", "NativeCallClaims", "Noctium.Frontend"),
            ("Noctium.Compiler", "ArtifactBytes", None),
            ("Noctium.Cli Noctium.Frontend", "ArtifactBytes", "Noctium.Backend.ArtifactBytes"),
            ("Noctium.Backend.ArtifactBytes", "ArtifactBytes", None),
        ):
            with self.subTest(build=build, fixture=fixture), tempfile.TemporaryDirectory(dir=SCRATCH) as directory:
                path = Path(directory) / "fixture.json"
                path.write_text(json.dumps({"replay": [
                    f"lake build {build}", f"lake env lean tests/{fixture}.lean",
                ]}))
                result = run(path)
                if missing is None:
                    self.assertEqual(result.returncode, 0, result.stderr)
                    self.assertIn("direct fixture after prebuild", result.stdout)
                else:
                    self.assertEqual(result.returncode, 1)
                    self.assertIn(f"{path}:/replay/1:", result.stderr)
                    self.assertIn(f"needs an earlier lake build covering {missing}", result.stderr)

    def test_unknown_fixtures_and_multiple_lines_report_the_command_index(self) -> None:
        for command, reason in (
            ("lake env lean tests/Unknown.lean", "unsupported Lean fixture"),
            ("lake env lean --run NoctiumMain.lean compile tests/Unknown.lean", "unsupported Lean fixture"),
            ("lake exe noctium compile tests/Unknown.lean", "unsupported Lean fixture"),
            ("lake build Noctium.Cli\nNoctium.Compiler", "expected a single command line"),
        ):
            with self.subTest(command=command), tempfile.TemporaryDirectory(dir=SCRATCH) as directory:
                path = Path(directory) / "unsupported.json"
                path.write_text(json.dumps({"replay": ["lake build noctium", command]}))
                result = run(path)
                self.assertEqual(result.returncode, 1)
                self.assertIn(f"{path}:/replay/1: unsupported command layout", result.stderr)
                self.assertIn(reason, result.stderr)

    def test_background_commands_and_nul_do_not_supply_a_prebuild(self) -> None:
        compile_command = "lake exe noctium compile tests/modules/JubjubGenericIdentity.lean"
        for command, reason in (
            (f"{compile_command} &", "background operator"),
            (f"{compile_command} --output out&", "background operator"),
            (f"{compile_command} --output out\0", "embedded NUL"),
        ):
            with self.subTest(command=command), tempfile.TemporaryDirectory(dir=SCRATCH) as directory:
                path = Path(directory) / "unsupported-prebuild.json"
                path.write_text(json.dumps({"replay": [
                    command, "lake env lean tests/NativeCallClaims.lean",
                ]}))
                result = run(path)
                self.assertEqual(result.returncode, 1)
                self.assertIn(f"{path}:/replay/0: unsupported command layout: {reason}", result.stderr)
                self.assertEqual(result.stdout, "")

    def test_literal_ampersands_remain_valid_arguments(self) -> None:
        for argument in ('"$scratch/out&tags"', "'&'", r"out\&tags"):
            with self.subTest(argument=argument), tempfile.TemporaryDirectory(dir=SCRATCH) as directory:
                path = Path(directory) / "quoted-output.json"
                path.write_text(json.dumps({"replay": [
                    "lake exe noctium compile tests/modules/JubjubGenericIdentity.lean "
                    f"--output {argument}",
                    "lake env lean tests/NativeCallClaims.lean",
                ]}))
                result = run(path)
                self.assertEqual(result.returncode, 0, result.stderr)
                self.assertIn("self-building compile", result.stdout)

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
