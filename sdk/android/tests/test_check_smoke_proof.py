"""Exercise the preflight with synthetic packages and the tracked witness operation."""

import importlib.util
import json
import os
from pathlib import Path
import runpy
import tempfile
import unittest
from unittest.mock import patch


HERE = Path(__file__).resolve().parent
SPEC = importlib.util.spec_from_file_location("smoke_proof", HERE / "check-smoke-proof.py")
CHECK = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(CHECK)
ARCHIVE = runpy.run_path(str(HERE / "test_check_android_aar.py"))
DEVICE = runpy.run_path(str(HERE / "test_check_smoke_emulator.py"))
FIXTURES = HERE.parents[2] / "runtime/tests/fixtures/witness/321"
SERIAL = DEVICE["SERIAL"]
SRS = b"synthetic K9 parameters"


def encoded(obj):
    return json.dumps(obj, sort_keys=True).encode()


class ProofPreflightTests(unittest.TestCase):
    def setUp(self):
        directory = tempfile.TemporaryDirectory()
        self.addCleanup(directory.cleanup)
        root = Path(directory.name)
        self.aar = root / "sdk.aar"
        self.apk = root / "proof smoke.apk"
        self.aar.write_bytes(ARCHIVE["archive_bytes"](ARCHIVE["aar_members"]()))
        self.log = root / "adb.log"
        self.adb = root / "adb"
        self.adb.write_text(DEVICE["FAKE_ADB"])
        self.adb.chmod(0o755)
        emulator = root / "emulator"
        emulator.write_text('#!/bin/sh\n[ "$1" = -version ] || exit 90\necho "Android emulator version 35.2.10.0 (build_id 123)"\n')
        emulator.chmod(0o755)
        self.device = {"state": "device", "emulator": "1", "api": "35", "boot": "1",
                       "abi": "arm64-v8a", "fingerprint": "aosp/example/device:15/AB/123:user/test"}
        env = patch.dict(os.environ, ADB=str(self.adb), ANDROID_EMULATOR=str(emulator),
                         FAKE_ADB_SERIAL=SERIAL, FAKE_ADB_LOG=str(self.log))
        env.start()
        self.addCleanup(env.stop)
        pin = patch.object(CHECK, "SRS_SHA256", CHECK.digest(SRS))
        pin.start()
        self.addCleanup(pin.stop)
        self.files = {
            "profile/target.json": CHECK.TARGET.read_bytes(),
            "keys/entrypoint.prover": b"fake prover", "keys/entrypoint.verifier": b"fake verifier",
        }
        for role, suffix in (("plan/entrypoint.impact.json", ".impact.json"),
                             ("witness/entrypoint.binding.json", ".witness.json"),
                             ("witness/entrypoint.control.json", ".witness.control.json"),
                             ("circuit/entrypoint.zkir", ".zkir")):
            self.files[role] = (FIXTURES / (CHECK.OPERATION + suffix)).read_bytes()

    def package(self, *, target=None, changes=None, manifest=None):
        entries = [{"path": path, "size": len(data), "sha256": CHECK.digest(data)}
                   for path, data in self.files.items()]
        document = {"kind": "noctium-public-entrypoint-bundle", "schemaVersion": 2,
                    "profile": CHECK.PROFILE, "entries": entries,
                    "ledgerRevision": "e95ea686c5c586be7607af360b24f8e296cf6114",
                    "zkirRevision": "57039d9cb4648424f563197b07be89dd198df704"}
        document.update(manifest or {})
        manifest_bytes = encoded(document)
        pin = CHECK.digest(manifest_bytes)
        descriptor = {"abiVersion": 1, "k": 9, "profile": CHECK.PROFILE, "ttl": 2000000000,
                      "trustedManifestSha256": pin, "proofParametersSha256": CHECK.digest(SRS)}
        descriptor.update(target or {})
        members = {
            CHECK.LIB: ARCHIVE["elf"](), "classes.dex": b"synthetic", "AndroidManifest.xml": b"fake",
            "assets/plan.json": (FIXTURES / "TypedWitness.scalarHost.control.json").read_bytes(),
            "assets/proof/target.json": encoded(descriptor), "assets/proof/srs": SRS,
            CHECK.BUNDLE + "manifest.json": manifest_bytes,
            **{CHECK.BUNDLE + path: value for path, value in self.files.items()},
        }
        members.update(changes or {})
        self.apk.write_bytes(ARCHIVE["archive_bytes"](members))
        return pin

    def check(self, pin):
        os.environ["FAKE_ADB_SCENARIO"] = json.dumps(self.device)
        return CHECK.preflight(SERIAL, self.aar, self.apk, pin)

    def accept_package(self):
        self.check(self.package())
        self.log.unlink()

    def test_claim_requires_explicit_mode_and_checked_artifacts(self):
        self.accept_package()
        plan_path = "plan/entrypoint.impact.json"
        plan = json.loads(self.files[plan_path])
        plan.update(contractName="PrivateClaim", nativeCircuitFile="PrivateClaim.claim.zkir")
        self.files[plan_path] = encoded(plan)
        self.files.pop("witness/entrypoint.binding.json")
        self.files.pop("witness/entrypoint.control.json")
        claim = "assets/proof/synthetic-claim.json"
        inputs = b"synthetic development inputs"
        pins = {
            "CLAIM_PLAN": CHECK.digest(self.files[plan_path]),
            "CLAIM_CIRCUIT": CHECK.digest(self.files["circuit/entrypoint.zkir"]),
            "CLAIM_INPUTS": CHECK.digest(inputs),
        }
        with patch.multiple(CHECK, **pins):
            def prepare(**changes):
                return self.package(changes={claim: inputs, **changes})

            def check(pin):
                return CHECK.packages(self.aar, self.apk, pin, private_claim=True)

            pin = prepare()
            with self.assertRaisesRegex(ValueError, "wrong operation"):
                self.check(pin)
            self.assertEqual(check(pin)["operation"], "PrivateClaim.claim")
            with self.assertRaisesRegex(ValueError, "manifest digest"):
                check("0" * 64)
            with self.assertRaisesRegex(ValueError, "proof parameters"):
                check(prepare(**{"assets/proof/srs": b"other parameters"}))
            with self.assertRaisesRegex(ValueError, "synthetic PrivateClaim"):
                check(prepare(**{claim: b"other inputs"}))
            for path in (plan_path, "circuit/entrypoint.zkir"):
                with self.subTest(path=path), patch.dict(self.files):
                    self.files[path] += b" "
                    with self.assertRaisesRegex(ValueError, "PrivateClaim plan or circuit"):
                        check(prepare())
            self.assertFalse(self.log.exists())

    def test_records_identity_and_replay_argv_without_installing(self):
        pin = self.package()
        record = self.check(pin)
        self.assertEqual(record["status"], "preflight-only")
        self.assertEqual(record["fingerprint"], self.device["fingerprint"])
        self.assertEqual(record["hostEmulatorVersion"], "35.2.10.0 (build_id 123)")
        self.assertEqual(record["serial"], SERIAL)
        for name, value in (("aarSha256", CHECK.digest(self.aar.read_bytes())),
                            ("apkSha256", CHECK.digest(self.apk.read_bytes())),
                            ("profileSha256", CHECK.digest(CHECK.TARGET.read_bytes())),
                            ("manifestSha256", pin), ("operation", CHECK.OPERATION)):
            self.assertEqual(record["artifacts"][name], value)
        prefix = [str(self.adb), "-s", SERIAL]
        self.assertEqual(record["install"], prefix + ["install", str(self.apk)])
        self.assertEqual(record["instrument"], prefix + ["shell", "am", "instrument", "-w", "-r",
                                                         "org.noctium.sdk.tests/.WitnessSmoke"])
        queries = DEVICE["QUERIES"] + [["shell", "getprop", "ro.build.fingerprint"]]
        self.assertEqual([json.loads(line) for line in self.log.read_text().splitlines()],
                         [["-s", SERIAL, *query] for query in queries])

    def test_rejects_wrong_profile_and_package_changes_before_adb(self):
        self.accept_package()
        for kwargs, error in [
            ({"target": {"profile": "midnight-ledger-10"}}, "descriptor profile"),
            ({"target": {"k": 8}}, "K9 target descriptor"),
            ({"manifest": {"zkirRevision": "0" * 40}}, "bundle profile"),
            ({"manifest": {"ledgerRevision": "0" * 40}}, "bundle profile"),
            ({"manifest": {"schemaVersion": 1}}, "bundle profile"),
            ({"changes": {CHECK.LIB: ARCHIVE["elf"](machine=62)}}, "native libraries"),
            ({"changes": {"assets/proof/srs": b"wrong"}}, "proof parameters"),
            ({"changes": {CHECK.BUNDLE + "witness/entrypoint.control.json": b"{}"}}, "content mismatch"),
            # The replacement keeps the size, so only the digest can reject it.
            ({"changes": {CHECK.BUNDLE + "keys/entrypoint.verifier": b"FAKE verifier"}},
             "content mismatch for keys/entrypoint.verifier"),
            ({"changes": {CHECK.BUNDLE + "extra": b"extra"}}, "unexpected bundle payload"),
        ]:
            with self.subTest(error=error), self.assertRaisesRegex(ValueError, error):
                self.check(self.package(**kwargs))
        self.package()
        with self.assertRaisesRegex(ValueError, "manifest digest"):
            self.check("0" * 64)
        self.assertFalse(self.log.exists())

    def test_rejects_consistently_rehashed_wrong_operation_or_profile(self):
        self.accept_package()
        for path, change, cause in [
            ("plan/entrypoint.impact.json", {"entrypoint": "other"}, "wrong operation"),
            ("profile/target.json", {"ledger": "9.0"}, "bundle profile"),
            ("witness/entrypoint.control.json", {"binding": "{}"}, "witness binding"),
        ]:
            with self.subTest(path=path), patch.dict(self.files), self.assertRaisesRegex(ValueError, cause):
                self.files[path] = encoded({**json.loads(self.files[path]), **change})
                self.check(self.package())
        self.assertFalse(self.log.exists())

    def test_wrong_abi_or_missing_identity_never_runs_instrumentation(self):
        pin = self.package()
        self.check(pin)
        for key, value, error in [("abi", "x86_64", "expected arm64-v8a"),
                                  ("fingerprint", "", "fingerprint")]:
            with self.subTest(key=key), patch.dict(self.device), self.assertRaisesRegex(ValueError, error):
                self.device[key] = value
                self.check(pin)
        self.assertNotIn("instrument", self.log.read_text())
        self.assertNotIn("install", self.log.read_text())


if __name__ == "__main__":
    unittest.main()
