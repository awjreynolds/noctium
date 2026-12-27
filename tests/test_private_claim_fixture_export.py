"""Check the fixture allowlist and rollback without invoking a ledger or SDK."""

from hashlib import sha256
import json
from pathlib import Path
import runpy
import sys
import tempfile
import unittest
from unittest.mock import Mock, patch


ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts/proofs"))
try:
    EXPORTER = runpy.run_path(str(ROOT / "scripts/proofs/export-private-claim-fixture.py"))
finally:
    sys.path.pop(0)
HANDOFF = EXPORTER["handoff"]


class FixtureExportTest(unittest.TestCase):
    def setUp(self):
        experiments = ROOT / "build/experiments"
        experiments.mkdir(parents=True, exist_ok=True)
        scratch = tempfile.TemporaryDirectory(prefix="private-claim-fixture-test.", dir=experiments)
        self.addCleanup(scratch.cleanup)
        self.root = Path(scratch.name)
        self.raw = self.root / "raw"
        self.cache = self.root / "cache"
        self.files = {}

        def synthetic_pin(name):
            path = self.raw / name
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_bytes(name.encode())
            pin = sha256(path.read_bytes()).hexdigest()
            self.files[name] = pin
            return pin

        bundle = "material/native-bundle"
        entries = [
            {"path": name, "sha256": synthetic_pin(f"{bundle}/{name}")}
            for name in ("source/claim.lean", "plan/entrypoint.impact.json", "circuit/entrypoint.zkir",
                         "schema/noctium.json", "schema/noctium_native.h", "profile/target.json",
                         "keys/entrypoint.prover", "keys/entrypoint.verifier",
                         "provenance/native-zkir.json")
        ]
        manifest = self.raw / bundle / "manifest.json"
        manifest.write_text(json.dumps({"entries": entries}))
        manifest_pin = sha256(manifest.read_bytes()).hexdigest()
        self.files[f"{bundle}/manifest.json"] = manifest_pin
        for role in ("prover", "verifier"):
            name = f"material/keygen/claim.{role}"
            path = self.raw / name
            path.parent.mkdir(parents=True, exist_ok=True)
            payload = self.raw / bundle / "keys" / f"entrypoint.{role}"
            path.write_bytes(payload.read_bytes())
            self.files[name] = self.files[f"{bundle}/keys/entrypoint.{role}"]
        record = {
            "material": dict(manifestSha256=manifest_pin,
                             proverKeySha256=self.files["material/keygen/claim.prover"],
                             verifierKeySha256=self.files["material/keygen/claim.verifier"],
                             srsSha256=synthetic_pin("params/bls_midnight_2p9")),
            "specification": dict(nativeToolchainSha256=synthetic_pin("public/native-toolchain.json"),
                                  authoritySha256=synthetic_pin("material/verified-authority.json"),
                                  ledgerParametersSha256=synthetic_pin("material/chain.params")),
            "specificationSha256": synthetic_pin("public/specification.json"),
            "helperProvenanceSha256": synthetic_pin("public/helper-provenance.json"),
            "materialManifestSha256": synthetic_pin("material/manifest.json"),
            "keygenInvocationSha256": synthetic_pin("material/keygen-invocation.json"),
            "deploymentSha256": synthetic_pin("execution/deployment.json"),
            "auditSha256": synthetic_pin("audit/audit.json"),
        }
        self.enterContext(patch.object(HANDOFF, "reviewed_record", return_value=record))
        self.audit = Mock(return_value=record)
        self.enterContext(patch.dict(HANDOFF.K9, {
            "SYNTHETIC": synthetic_pin("private/synthetic-claim.json"), "audit": self.audit,
        }))
        self.enterContext(patch.dict(EXPORTER["raw_pins"].__globals__, {
            "SOURCE_PROVENANCE_PIN": synthetic_pin("public/helper-source-commit.json"),
        }))
        required_funding = ["bls_midnight_2p12", *HANDOFF.FUNDING["DUST"]]
        pins = {}
        for name in required_funding:
            path = self.cache / name
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_bytes(name.encode())
            pins[name] = sha256(path.read_bytes()).hexdigest()
        srs = pins.pop("bls_midnight_2p12")
        self.enterContext(patch.dict(HANDOFF.FUNDING, {"SRS": {12: srs}, "DUST": pins}))

    def test_copies_only_the_24_reviewed_inputs(self):
        for name in ("private/journal/state.json", "private/wallet.json", "audit/request.json",
                     "execution/execution.log", "public/ledger.tar", "params/bls_midnight_2p12"):
            path = self.raw / name
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_bytes(b"synthetic excluded file")
        pins, _ = EXPORTER["validate"](self.raw, self.cache)
        self.assertEqual(pins, self.files)
        self.assertEqual(len(pins), 24)
        output = self.root / "export"
        EXPORTER["export"](self.raw, output, pins)
        actual = {path.relative_to(output).as_posix() for path in output.rglob("*") if path.is_file()}
        self.assertEqual(actual, self.files.keys())
        self.assertEqual(output.stat().st_mode & 0o777, 0o700)
        self.assertEqual([call.args for call in self.audit.call_args_list], [(self.raw,), (output,)])

    def test_refuses_changed_bytes_and_links_before_replay_audit(self):
        for name in ("private/synthetic-claim.json", "public/helper-source-commit.json",
                     "execution/deployment.json", "material/native-bundle/keys/entrypoint.verifier"):
            with self.subTest(name=name):
                path = self.raw / name
                payload = path.read_bytes()
                path.write_bytes(payload + b" changed")
                try:
                    with self.assertRaisesRegex(ValueError, "^K9 development handoff rejected: fixture file digest$"):
                        EXPORTER["validate"](self.raw)
                finally:
                    path.write_bytes(payload)
        path = self.raw / "audit"
        actual = self.root / "dereferenced"
        path.rename(actual)
        path.symlink_to(actual, target_is_directory=True)
        with self.assertRaisesRegex(ValueError, "^K9 development handoff rejected: regular file path$"):
            EXPORTER["validate"](self.raw)
        self.audit.assert_not_called()

    def test_funding_cache_is_optional_and_checked_separately(self):
        (self.cache / "dust/11/spend.verifier").write_bytes(b"changed")
        self.assertEqual(EXPORTER["validate"](self.raw)[0], self.files)
        with self.assertRaisesRegex(ValueError, "^K9 development handoff rejected: fixture file digest$"):
            EXPORTER["validate"](self.raw, self.cache)

    def test_changed_input_rolls_back_and_existing_output_is_preserved(self):
        pins, _ = EXPORTER["validate"](self.raw)
        output = self.root / "export"
        output.mkdir()
        marker = output / "existing"
        marker.write_bytes(b"existing user data")
        with self.assertRaisesRegex(FileExistsError, "/export'"):
            EXPORTER["export"](self.raw, output, pins)
        self.assertEqual(marker.read_bytes(), b"existing user data")
        marker.unlink()
        output.rmdir()
        changed = self.raw / "execution/deployment.json"
        changed.write_bytes(b"changed after validation")
        with self.assertRaisesRegex(ValueError, "^K9 development handoff rejected: source digest$"):
            EXPORTER["export"](self.raw, output, pins)
        self.assertFalse(output.exists())
        self.assertEqual(changed.read_bytes(), b"changed after validation")


if __name__ == "__main__":
    unittest.main()
