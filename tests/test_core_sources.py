"""Check that the core comparator knows every source it needs before Lean compiles anything.

python3 -B tests/test_core_sources.py
"""

import json
from pathlib import Path
import runpy
import shutil
import tempfile
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
CHECK = runpy.run_path(str(ROOT / "scripts/proofs/check-core-promises.py"))


class CoreSources(unittest.TestCase):
    def test_the_list_holds_every_import_and_every_pinned_text(self):
        trusted = json.loads((CHECK["REVIEW"] / "sources.json").read_text())
        CHECK["check_sources"](ROOT, CHECK["REVIEW"], trusted)

    def test_each_missing_or_unused_source_is_refused(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            review = root / "review"
            review.mkdir()
            (review / "Challenge.lean.in").write_text("import Noctium.First\nimport Lean\n")
            (review / "Solution.lean").write_text("import Noctium.Second\n")
            (review / "lines.json").write_text(json.dumps({"a": {"source": "runtime/src/lib.rs#a"}}))
            (root / "Noctium").mkdir()
            for name, text in (("First", "import Noctium.Third"), ("Second", ""), ("Third", "")):
                (root / f"Noctium/{name}.lean").write_text(f"{text}\n")
            whole = {f"Noctium/{name}.lean": "" for name in ("First", "Second", "Third")}
            whole |= {"runtime/src/lib.rs": "", "lean-toolchain": ""}
            CHECK["check_sources"](root, review, whole)
            for name in whole.keys() - {"lean-toolchain"}:
                with self.subTest(name), self.assertRaisesRegex(ValueError, f"core sources lack .*{name}"):
                    CHECK["check_sources"](root, review, {key: "" for key in whole if key != name})
            for name in ("Noctium/Old.lean", "runtime/src/old.rs"):
                with self.subTest(name), self.assertRaisesRegex(ValueError, f"without use: .*{name}"):
                    CHECK["check_sources"](root, review, {**whole, name: ""})

    def test_an_incomplete_list_stops_before_lean_runs(self):
        with tempfile.TemporaryDirectory() as directory:
            review = Path(directory, "review")
            shutil.copytree(CHECK["REVIEW"], review)
            trusted = json.loads((review / "sources.json").read_text())
            trusted.pop("Noctium/IR.lean")
            (review / "sources.json").write_text(json.dumps(trusted))
            project = Path(directory, "project")
            with patch.dict(CHECK["prepare"].__globals__, REVIEW=review), self.assertRaisesRegex(
                ValueError, "core sources lack .*Noctium/IR.lean"
            ):
                CHECK["prepare"](project)
            self.assertFalse(project.exists())


if __name__ == "__main__":
    unittest.main()
