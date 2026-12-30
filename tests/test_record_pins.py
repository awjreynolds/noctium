from contextlib import redirect_stdout
import hashlib
import io
import json
from pathlib import Path
import runpy
import tempfile
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
PINS = runpy.run_path(str(ROOT / "scripts/record_pins.py"))
CLAIM = runpy.run_path(str(ROOT / "scripts/proofs/record-claim-pins.py"))
SCOPE = PINS["main"].__globals__


class RecordPins(unittest.TestCase):
    def setUp(self):
        directory = tempfile.TemporaryDirectory()
        self.addCleanup(directory.cleanup)
        self.root = Path(directory.name)
        self.enterContext(patch.dict(SCOPE, compiler_digest=lambda *_: "a"))
        for names in PINS["OWNERS"].values():
            for name in names:
                (self.root / name).parent.mkdir(parents=True, exist_ok=True)
                self.write(name)

    def write(self, name, compiler="a", **fields):
        (self.root / name).write_text(json.dumps({"compilerDigest": compiler, "name": name} | fields))

    def run_main(self, *arguments):
        with patch.dict(SCOPE, ROOT=self.root), patch.dict(PINS["load"].__globals__, ROOT=self.root), \
                patch("sys.argv", ["record_pins.py", *arguments]), \
                patch.object(PINS["load"], "__defaults__", (self.root,)), \
                patch.object(PINS["pins_of"], "__defaults__", (self.root,)), \
                patch.object(PINS["save"], "__defaults__", (self.root, None)), \
                patch.object(PINS["digests"], "__defaults__", (self.root,)), redirect_stdout(io.StringIO()):
            PINS["main"]()

    def pins(self, owner):
        return self.root / PINS["PINS"] / f"{owner}.json"

    def test_a_record_and_its_pin_change_only_together(self):
        record = self.root / PINS["OWNERS"]["pairs"][2]
        self.run_main("write", "pairs")
        self.run_main("check", "pairs")
        self.write(PINS["OWNERS"]["pairs"][2], height=9)
        with self.assertRaisesRegex(SystemExit, record.name):
            self.run_main("check", "pairs")
        self.run_main("write", "pairs")
        self.run_main("check", "pairs")
        path = self.pins("pairs")
        path.write_text(path.read_text().replace(hashlib.sha256(record.read_bytes()).hexdigest(), "0" * 64))
        with self.assertRaisesRegex(SystemExit, record.name):
            self.run_main("check", "pairs")

    def test_mixed_steps_require_each_checkout_scope(self):
        witness = ("contracts/WitnessSource.lean",)
        scopes = {(): "proof", ("examples/BoundedScalars.lean",): "bounded",
                  witness: "single", (*witness, "tests/PairPrivateCaller.lean"): "private"}
        with patch.dict(SCOPE, compiler_digest=lambda root, commit, *paths: scopes[paths]):
            for owner, values in (("bounded", ["bounded", "proof"]), ("pairs", ["single"] * 5 + ["private"] * 2)):
                names = PINS["OWNERS"][owner]
                for name, value in zip(names, values, strict=True):
                    self.write(name, value)
                self.run_main("write", owner)
                self.run_main("check", owner)
                for name in names:
                    self.write(name, values[0])
                with self.assertRaisesRegex(ValueError, "compiler differs from the checkout"):
                    self.run_main("write", owner)

    def test_the_records_of_one_step_come_from_one_compiler(self):
        name = PINS["OWNERS"]["pairs"][3]
        self.write(name, "a", originalReport={"compilerDigest": "b"})
        with self.assertRaisesRegex(ValueError, "name 2 compilers"):
            self.run_main("write", "pairs")
        self.assertFalse(self.pins("pairs").exists())

    def test_other_names_values_and_duplicates_are_refused(self):
        self.run_main("write", "bounded")
        path = self.pins("bounded")
        pins = json.loads(path.read_text())
        first = next(iter(pins))
        for text, reason in ((json.dumps({first: pins[first]}), "other names"),
                             (json.dumps(pins | {"extra": "0" * 64}), "other names"),
                             (json.dumps(pins | {first: "0" * 63}), "is not a digest"),
                             (json.dumps(pins | {first: 1}), "is not a digest"),
                             ('{"a": "1", "a": "1"}', "duplicate field")):
            path.write_text(text)
            with self.subTest(text=text), self.assertRaisesRegex(ValueError, reason):
                self.run_main("check", "bounded")

    def test_the_programs_of_a_claim_recovery_are_named(self):
        with self.assertRaisesRegex(SystemExit, "auditor, rustTests"):
            self.run_main("write", "claim-recovery", "--program", "auditor", "a" * 64)
        self.assertFalse(self.pins("claim-recovery").exists())
        self.run_main("write", "claim-recovery", "--program", "auditor", "a" * 64, "--program", "rustTests", "b" * 64)
        self.assertEqual(json.loads(self.pins("claim-recovery").read_text())["auditor"], "a" * 64)

    def test_native_drivers_pin_the_committed_inputs(self):
        tests = ROOT / "runtime/tests"
        for name in ("curve25519_reduce_64", "curve25519_scalar_arithmetic",
                     "field_wrapped_narrow", "field_zero_range_cast"):
            with self.subTest(driver=name):
                folder = tests / "fixtures" / name.replace("_", "-") / "321"
                plan, = folder.glob("*.impact.json")
                driver = (tests / f"{name}.rs").read_text()
                self.assertIn(str(plan.relative_to(tests)), driver)
                self.assertIn(hashlib.sha256(plan.read_bytes()).hexdigest(), driver)
        source = (ROOT / "examples/BoundedScalars.lean").read_bytes()
        for name in ("bounded_scalars_proof_binding", "bounded_scalars_cost"):
            with self.subTest(driver=name):
                self.assertIn(hashlib.sha256(source).hexdigest(), (tests / f"{name}.rs").read_text())

    def test_the_committed_records_match_their_pins(self):
        with redirect_stdout(io.StringIO()), patch("sys.argv", ["record_pins.py", "check", "all"]):
            PINS["main"]()
        manifest = (ROOT / PINS["PINS"] / "private-claim-manifest.sha256").read_text()
        self.assertEqual(manifest, PINS["claim_pins"]()["nativeManifest"])
        fixture = ROOT / "tests/fixtures/claim-manifests/deployment.json"
        self.assertEqual(manifest, hashlib.sha256(fixture.read_bytes()).hexdigest())

    def test_claim_pins_come_from_the_files_of_the_run(self):
        run = self.root / "run"
        for name, path in CLAIM["FILES"].items():
            (run / path).parent.mkdir(parents=True, exist_ok=True)
            (run / path).write_text(name)
        (run / CLAIM["FILES"]["deployment"]).write_text('{"deployment": {"receipt": {"contractState": [1, 2]}}}')
        source = {"runtimeSourceCommit": "c" * 40, "runtimeSourceTree": "d" * 40}
        (run / CLAIM["FILES"]["sourceProvenance"]).write_text(json.dumps(source))
        (run / CLAIM["FILES"]["archiveReport"]).write_text(json.dumps({"archiveSha256": "e" * 64, "archiveBytes": 7}))
        pins = CLAIM["pins_of_run"](run, b"ledger")
        self.assertEqual(set(pins), PINS["CLAIM"])
        self.assertEqual(pins["helper"], hashlib.sha256(b"helper").hexdigest())
        self.assertEqual(pins["initialState"], hashlib.sha256(b"\x01\x02").hexdigest())
        self.assertEqual((pins["archive"], pins["archiveBytes"]), ("e" * 64, 7))
        PINS["save"]("private-claim", pins, self.root, PINS["CLAIM"])
        self.assertEqual(PINS["claim_pins"](self.root), pins)
        for change in ({"archiveBytes": True}, {"runtimeSourceCommit": "c" * 64}):
            with self.subTest(change=change), self.assertRaisesRegex(ValueError, "is not a digest"):
                PINS["save"]("private-claim", pins | change, self.root, PINS["CLAIM"])


if __name__ == "__main__":
    unittest.main()
