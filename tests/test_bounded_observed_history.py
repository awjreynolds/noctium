"""Check bounded observed-history replay without launching Lean or its exporter."""
from hashlib import sha256
import json
from pathlib import Path
import re
import runpy
import sys
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import Mock, patch

ROOT = Path(__file__).resolve().parents[1]
CHECKER = runpy.run_path(str(ROOT / "scripts/proofs/check-bounded-observed-history.py"))
ARTIFACTS = None
FILES = {
    "noctium.json": b'{"contract":"fixture"}\n',
    "BoundedScalars.apply.impact.json": b'{\r\n  "plan": [0,1]\r\n}\n',
    "BoundedScalars.apply.zkir": b"\x00\xff\x80zkir\n",
}
MODULE = "BoundedScalarsObservedHistoryCertificate"
THEOREMS = ["call_decoded", "plan_schedule", "source_history", "history_shape"]
ROOTS = [f"{MODULE}.{name}" for name in THEOREMS]
AXIOMS = ["propext", "Classical.choice", "Quot.sound"]


def flip(data):
    return data[:-1] + bytes([data[-1] ^ 1])


class ObservedHistory(unittest.TestCase):
    def setUp(self):
        parent = ROOT / "build/experiments"
        parent.mkdir(parents=True, exist_ok=True)
        self.work = Path(self.enterContext(TemporaryDirectory(prefix="observed-history-test.", dir=parent)))
        self.artifacts = self.work / "artifacts"
        self.artifacts.mkdir()
        self.files = FILES if ARTIFACTS is None else {
            name: (ARTIFACTS / name).read_bytes() for name in FILES
        }
        if ARTIFACTS is None:
            pins = {name: sha256(data).hexdigest() for name, data in self.files.items()}
            self.enterContext(patch.dict(CHECKER["FOUNDATION"]["ARTIFACT_PINS"], {"BoundedScalars.apply": pins}))
        for name, data in self.files.items():
            (self.artifacts / name).write_bytes(data)
        self.assertEqual(CHECKER["read_artifacts"](self.artifacts), self.files)

    def test_each_ledger_byte_pin_is_checked_before_lean(self):
        build = Mock(side_effect=AssertionError("Lean ran before ledger admission"))
        with patch.dict(CHECKER["PRODUCER"], producer_env=build):
            for name, data in self.files.items():
                with self.subTest(file=name):
                    path = self.artifacts / name
                    path.write_bytes(flip(data))
                    with self.assertRaisesRegex(ValueError, re.escape(name) + " differs from reviewed evidence"):
                        CHECKER["replay"](self.artifacts)
                    path.write_bytes(data)
        build.assert_not_called()

    def test_ledger_inputs_reject_empty_and_symlinked_files(self):
        for name, data in self.files.items():
            with self.subTest(file=name):
                path = self.artifacts / name
                path.write_bytes(b"")
                with self.assertRaisesRegex(ValueError, re.escape(name) + " differs from reviewed evidence"):
                    CHECKER["read_artifacts"](self.artifacts)
                original = path.rename(self.work / name)
                original.write_bytes(data)
                path.symlink_to(original)
                with self.assertRaisesRegex(ValueError, "expected a regular file"):
                    CHECKER["read_artifacts"](self.artifacts)
                path.unlink()
                original.rename(path)

    def test_export_pin_rejects_empty_and_symlinked_files(self):
        original = self.work / "original.ndjson"
        raw = b'{"synthetic":"history export"}\n'
        original.write_bytes(raw)
        pin = sha256(raw).hexdigest()
        CHECKER["require_export_pin"](original, pin)
        alternate = self.work / "alternate.ndjson"
        alternate.write_bytes(b"")
        with self.assertRaisesRegex(ValueError, "expected a bounded Lean export"):
            CHECKER["require_export_pin"](alternate, sha256(b"").hexdigest())
        alternate.unlink()
        alternate.symlink_to(original)
        with self.assertRaisesRegex(ValueError, "expected a bounded Lean export"):
            CHECKER["require_export_pin"](alternate, pin)

    def replay_without_lean(self, exporter, run, **kwargs):
        with (
            patch.dict(CHECKER["PRODUCER"], producer_env=Mock(return_value={}),
                       compile_module=Mock(), export=exporter),
            patch.object(CHECKER["subprocess"], "run", run),
        ):
            return CHECKER["replay"](self.artifacts, **kwargs)

    def test_generated_source_and_export_use_the_requested_artifacts_and_roots(self):
        proof = b'{"synthetic":"exact roots"}\n'

        def export(path, module, roots, _env):
            self.assertEqual(module, MODULE)
            self.assertEqual(roots, ROOTS + AXIOMS)
            source = (path.parent / f"{MODULE}.lean").read_text(encoding="utf-8")
            self.assertEqual(re.findall(r"^theorem (\w+)\b", source, re.M), THEOREMS)
            for symbol, name in (("planBytes", "BoundedScalars.apply.impact.json"),
                                 ("callBytes", "BoundedScalars.apply.zkir")):
                with self.subTest(definition=symbol):
                    definition = rf"^def {symbol} : ArtifactBytes\.Bytes := (\[[0-9, ]*\])$"
                    wire, = re.findall(definition, source, re.M)
                    self.assertEqual(bytes(json.loads(wire)), self.files[name])
            snapshot = path.parent / "artifacts"
            self.assertEqual({p.name: p.read_bytes() for p in snapshot.iterdir()}, self.files)
            path.write_bytes(proof)

        run = Mock()
        destination = self.work / "review.ndjson"
        result = self.replay_without_lean(export, run, export_path=destination)
        run.assert_called_once()
        self.assertEqual(destination.read_bytes(), proof)
        self.assertEqual(result["proofExportSha256"], sha256(proof).hexdigest())
        self.assertEqual(result["proofDeclarations"], ROOTS)
        self.assertEqual(result["status"], "exported-for-review")
        self.assertIs(result["releaseApproved"], False)

    def test_reviewed_replay_checks_each_export_pin_before_kernel(self):
        exports = {"proof.ndjson": b'{"synthetic":"proof"}\n', "axioms.ndjson": b'{"synthetic":"model"}\n'}
        pins = {key: sha256(data).hexdigest() for key, data in exports.items()}
        for changed in exports:
            with self.subTest(export=changed):
                def export(path, _module, _roots, _env):
                    raw = exports[path.name]
                    path.write_bytes(flip(raw) if path.name == changed else raw)

                run = Mock()
                with patch.dict(CHECKER["replay"].__globals__, PROOF_PIN=pins["proof.ndjson"],
                                AXIOM_MODEL_PIN=pins["axioms.ndjson"]):
                    with self.assertRaisesRegex(ValueError, "export pin mismatch: " + re.escape(changed)):
                        self.replay_without_lean(export, run)
                run.assert_called_once()  # Only the ledger identity probe. No kernel audit request.


if __name__ == "__main__":
    if sys.argv[1:2] == ["--artifacts"]:
        ARTIFACTS = Path(sys.argv[2]).resolve(strict=True)
        del sys.argv[1:3]
    unittest.main()
