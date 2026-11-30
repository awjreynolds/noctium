"""Check the offline verifier for both retained Compact comparisons."""

from hashlib import sha256
import json
from pathlib import Path
import runpy
import subprocess
import sys
import tempfile
import unittest


ROOT = Path(__file__).resolve().parents[1]
CHECKER = ROOT / "scripts/check-compact-comparison-record.py"
RECORD = ROOT / "tests/compact/list-head-comparison-v1/record.json"
MAP_RECORD = ROOT / "tests/compact/map-is-empty-comparison-v1/record.json"


def run_checker(*args):
    return subprocess.run(
        [sys.executable, str(CHECKER), *args],
        cwd=ROOT,
        capture_output=True,
        text=True,
        check=False,
    )


class CompactComparisonRecordTests(unittest.TestCase):
    def test_retained_records_pass(self):
        result = run_checker()
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertEqual(result.stdout.splitlines(), [
            "Compact List.head comparison record verified",
            "Compact Map.isEmpty comparison record verified",
        ])

    def test_each_record_passes_individually(self):
        for record in (RECORD, MAP_RECORD):
            with self.subTest(record=record):
                result = run_checker("--record", str(record))
                self.assertEqual(result.returncode, 0, result.stdout + result.stderr)

    def test_changed_fixture_digest_rejects(self):
        for source, fixture in [
            (RECORD, "tests/NativeScalarListMaybe.lean"),
            (MAP_RECORD, "runtime/tests/collection_reads.rs"),
        ]:
            with self.subTest(record=source):
                record = json.loads(source.read_bytes())
                record["inputs"][fixture] = "0" * 64
                with tempfile.TemporaryDirectory() as directory:
                    path = Path(directory) / "changed-record.json"
                    path.write_text(json.dumps(record), encoding="utf-8")
                    result = run_checker("--record", str(path))
                self.assertNotEqual(result.returncode, 0)
                self.assertIn(f"input digest mismatch: {fixture}", result.stderr)

    def test_changed_map_output_rejects_even_with_updated_digest(self):
        checker = runpy.run_path(str(CHECKER))
        verify_outputs = checker["verify_retained_outputs"]
        feature = checker["MAP_FEATURE"]
        comparison = checker["COMPARISONS"][feature]
        error = checker["VerificationError"]
        record = json.loads(MAP_RECORD.read_bytes())
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory).resolve()
            verify_outputs.__globals__["ROOT"] = root
            for path in record["outputs"]:
                output = root / path
                output.parent.mkdir(parents=True, exist_ok=True)
                output.write_bytes((ROOT / path).read_bytes())
            verify_outputs(record, feature, comparison)

            path = f"{comparison.directory}/compact.json"
            output = root / path
            compact = json.loads(output.read_bytes())
            compact["observations"][2]["isEmpty"] = True
            output.write_text(json.dumps(compact), encoding="utf-8")
            with self.assertRaisesRegex(error, "output digest mismatch"):
                verify_outputs(record, feature, comparison)
            record["outputs"][path] = sha256(output.read_bytes()).hexdigest()
            with self.assertRaisesRegex(error, "Compact Map.isEmpty observations mismatch"):
                verify_outputs(record, feature, comparison)


if __name__ == "__main__":
    unittest.main()
