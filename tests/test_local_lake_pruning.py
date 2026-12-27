"""Exercise the local pruner against disposable cache trees only."""

import importlib.util
import json
import os
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch


ROOT = Path(__file__).resolve().parents[1]
spec = importlib.util.spec_from_file_location("pruner", ROOT / "scripts/prune-local-lake-cache.py")
pruner = importlib.util.module_from_spec(spec)
spec.loader.exec_module(pruner)


class PruningTest(unittest.TestCase):
    def setUp(self):
        scratch = ROOT / "build/experiments"
        scratch.mkdir(parents=True, exist_ok=True)
        temporary = tempfile.TemporaryDirectory(dir=scratch)
        self.addCleanup(temporary.cleanup)
        self.cache = Path(temporary.name) / ".lake/artifact-cache"
        self.records = self.cache / "outputs/noctium"
        self.blobs = self.cache / "artifacts"
        self.records.mkdir(parents=True)
        self.blobs.mkdir()
        self.stale = self.old(self.records / "0123456789abcdef.json", '{"data":{}}')
        self.orphan = self.old(self.blobs / "0123456789abcdef.olean")

    def old(self, path, value="sample"):
        path.write_text(value)
        os.utime(path, (1, 1))
        return path

    def prune(self, *flags):
        with patch.object(pruner, "shared_cache", return_value=self.cache), \
                patch("sys.argv", ["prune", *flags]):
            self.assertEqual(pruner.main(), 0)

    def test_preview_and_apply_preserve_shared_and_unrecognized_files(self):
        referenced = self.old(self.blobs / "1111111111111111.c")
        other = self.old(self.blobs / "2222222222222222")
        unrelated = self.old(self.blobs / "keep.txt")
        current = self.records / "aaaaaaaaaaaaaaaa.json"
        current.write_text(json.dumps({"data": {"o": [referenced.name]}}))
        sibling = self.records.parent / "dependency"
        sibling.mkdir()
        retained = self.old(sibling / self.stale.name, json.dumps({"data": other.name}))
        self.prune()
        self.assertTrue(self.stale.exists() and self.orphan.exists())
        self.prune("--apply")
        self.assertFalse(self.stale.exists())
        self.assertFalse(self.orphan.exists())
        for path in [current, referenced, retained, other, unrelated]:
            self.assertTrue(path.exists(), path)

    def test_invalid_retained_record_stops_before_deletion(self):
        (self.records / "eeeeeeeeeeeeeeee.json").write_text("{")
        with self.assertRaisesRegex(
            json.JSONDecodeError,
            r"Expecting property name enclosed in double quotes: line 1 column 2 \(char 1\)",
        ):
            self.prune("--apply")
        self.assertTrue(self.stale.exists() and self.orphan.exists())

    def test_linked_cache_directory_stops_before_deletion(self):
        moved = self.cache.parent / "elsewhere"
        self.blobs.rename(moved)
        self.blobs.symlink_to(moved, target_is_directory=True)
        with self.assertRaisesRegex(RuntimeError, "real Lake cache"):
            self.prune("--apply")
        self.assertTrue(self.stale.exists() and self.orphan.exists())

    def test_new_manifest_stops_before_deletion(self):
        scan = pruner.output_records

        def changing_scan(directory):
            records = scan(directory)
            if directory == self.cache / "outputs":
                (self.records / "bbbbbbbbbbbbbbbb.json").write_text("{}")
            return records

        with patch.object(pruner, "output_records", changing_scan):
            with self.assertRaisesRegex(RuntimeError, "changed during scan"):
                self.prune("--apply")
        self.assertTrue(self.stale.exists() and self.orphan.exists())


if __name__ == "__main__":
    unittest.main()
