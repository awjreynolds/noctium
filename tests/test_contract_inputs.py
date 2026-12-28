import json
from pathlib import Path
import runpy
import sys
import tempfile
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
REPLAY = runpy.run_path(str(ROOT / "scripts/replay-native-220.py"))


class ContractInputs(unittest.TestCase):
    def test_bundle_keys_match_both_recipe_inventories(self):
        inputs = [json.loads(REPLAY[name].read_bytes()) for name in ("RECIPES", "SUITES")]
        keys = {REPLAY["bundle_name"](part) for part in REPLAY["bundle_parts"](inputs)}
        self.assertEqual(keys, set(json.loads(REPLAY["BUNDLE_DIGESTS"].read_bytes())))

    def test_bundle_preflight_rejects_missing_and_extra_keys(self):
        check = REPLAY["check_bundle_keys"]
        inputs = [json.loads(REPLAY[name].read_bytes()) for name in ("RECIPES", "SUITES")]
        recorded = json.loads(REPLAY["BUNDLE_DIGESTS"].read_bytes())
        check(inputs, recorded)
        for key in recorded:
            missing = recorded.keys() - {key}
            extra = {key + ".extra"}
            for keys in (missing, missing | extra, recorded.keys() | extra):
                with self.subTest(key=key, size=len(keys)), self.assertRaisesRegex(
                        REPLAY["ReplayError"], "bundle keys"):
                    check(inputs, keys)

    def test_runner_rejects_key_drift_before_setup(self):
        runner = REPLAY["Runner"]
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "digests.json"
            path.write_text("{}")
            with patch.dict(runner.__init__.__globals__, BUNDLE_DIGESTS=path), \
                    patch.object(runner, "find_external", side_effect=AssertionError("started setup")), \
                    self.assertRaisesRegex(REPLAY["ReplayError"], "bundle keys"):
                runner(REPLAY["Inventory"](), path.parent)

    def test_rust_reads_shared_contracts(self):
        for test, fixture in (("constructor_preflight", "ConstructorPreflight"),
                              ("witness_control", "WitnessSource")):
            with self.subTest(test=test):
                reads = REPLAY["literal_reads"](ROOT / f"runtime/tests/{test}.rs")
                self.assertIn(ROOT / f"contracts/{fixture}.lean", reads)

    def test_runtime_cache_tracks_contract_bytes(self):
        digest = REPLAY["replay_cache_digest"]
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            (root / "runtime/tests").mkdir(parents=True)
            (root / "contracts").mkdir()
            (root / "runtime/tests/c.rs").write_text('include_bytes!("../../contracts/C.lean")')
            source = root / "contracts/C.lean"
            with patch.dict(digest.__globals__, ROOT=root):
                source.write_text("def c := 1")
                before = digest()
                source.write_text("def c := 2")
                self.assertNotEqual(before, digest())
