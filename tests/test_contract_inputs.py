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
            with self.subTest(key=key), self.assertRaisesRegex(REPLAY["ReplayError"], "bundle keys"):
                check(inputs, recorded.keys() - {key})
        with self.assertRaisesRegex(REPLAY["ReplayError"], "bundle keys"):
            check(inputs, recorded.keys() | {"extra"})
