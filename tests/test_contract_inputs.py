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

    def test_k7_reports_follow_the_bundled_contract(self):
        import hashlib
        scalar = runpy.run_path(str(ROOT / "sdk/typescript/test/prepare-qualification.py"))["SCALAR"]
        swift = runpy.run_path(str(ROOT / "scripts/proofs/record-swift-rust-k7.py"))
        android = (ROOT / "scripts/proofs/replay-android-rust-k7.sh").read_text()
        with self.subTest("Swift"):
            self.assertEqual(swift["SOURCE"], f"{scalar.source}:{scalar.name}")
        with self.subTest("Android"):
            self.assertIn('hashes["source"] = scalar_source(repo, fixture / "bundle")', android)
            self.assertIn('"source": f"{SCALAR.source}:{SCALAR.name}"', android)
            self.assertNotIn("tests/WitnessSource.lean", android)
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            bundle = root / "bundle"
            source = root / scalar.source
            source.parent.mkdir()
            source.write_bytes((ROOT / scalar.source).read_bytes())
            bundled = bundle / "source" / scalar.source
            bundled.parent.mkdir(parents=True)
            bundled.write_bytes(source.read_bytes())
            wrapper = root / "tests/WitnessSource.lean"
            wrapper.parent.mkdir()
            digest = hashlib.sha256(source.read_bytes()).hexdigest()
            row = dict(role="source", name=scalar.source, path="source/" + scalar.source,
                       size=source.stat().st_size, sha256=digest)

            def check(entries):
                (bundle / "manifest.json").write_text(json.dumps({"entries": entries}))
                return swift["scalar_source"](root, bundle)

            for text in ("first", "second"):
                wrapper.write_text(text)
                self.assertEqual(check([row]), digest)
            faults = [[], [row, row], [row | {"extra": True}]]
            for key in row:
                faults.extend(([row | {key: "wrong"}], [{k: v for k, v in row.items() if k != key}]))
            message = "scalar bundle source differs"
            for entries in faults:
                with self.subTest(entries=entries), self.assertRaisesRegex(ValueError, message):
                    check(entries)
            bundled.write_text("different")
            with self.assertRaisesRegex(ValueError, message):
                check([row])


if __name__ == "__main__":
    unittest.main()
