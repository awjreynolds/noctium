"""Focused checks for the PrivateClaim split emission and trust-input join."""
import copy
import importlib.util
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
DRIVER = ROOT / "scripts/proofs/check-private-claim-artifacts.py"
SPEC = importlib.util.spec_from_file_location("private_claim_artifacts", DRIVER)
CHECK = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(CHECK)

CONSTRUCTOR = CHECK.BIND["FOUNDATION_CONSTRUCTORS"]["PrivateClaim.claim"]


class ArtifactMeasurementTests(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.directory = Path(temp.name)
        self.profile = CHECK.json_file(ROOT / CHECK.PROFILE)
        self.calls = []
        with patch.object(CHECK, "run", side_effect=self.emit):
            self.artifacts = CHECK.emit_artifacts(ROOT, self.directory, {})
        self.files = CHECK.artifact_digests(self.directory)
        self.manifest = CHECK.json_file(self.artifacts / "noctium.json")

    def emit(self, command, source, env):
        # Small, isolated metadata fixtures. No proof or runtime evidence.
        self.assertEqual(command[:5], [str(ROOT / ".lake/build/bin/noctium"), "compile",
                                       "examples/PrivateClaim.lean", "--target", CHECK.PROFILE])
        self.assertEqual(command[5:8:2], ["--emit", "--output"])
        self.assertEqual(source, ROOT)
        role, directory = command[6], Path(command[8])
        self.calls.append((role, directory))
        directory.mkdir(exist_ok=True)
        target = {"target": self.profile["name"], "targetProfile": self.profile}
        if role == "ledger":
            circuit = "PrivateClaim.claim.zkir"
            plan = "PrivateClaim.claim.impact.json"
            CHECK.save(directory / circuit, {"instructions": []})
            CHECK.save(directory / plan, {**target, "contractName": "PrivateClaim", "entrypoint": "claim",
                                          "nativeCircuitFile": circuit, "circuit": {"name": "claimRelation"}})
            entry = {"name": "claim", "nativeCircuitFile": circuit, "nativePlanFile": plan,
                     "nativePlanSha256": CHECK.sha(directory / plan), "circuit": "claimRelation",
                     "nativeCircuitSha256": CHECK.sha(directory / circuit)}
            manifest = {**target, "schemaVersion": 4, "roles": [role], "circuits": [],
                        "contracts": [{"name": "PrivateClaim", "entrypoints": [entry],
                                       "constructor": CONSTRUCTOR}],
                        "artifacts": [{"role": role, "file": name} for name in (plan, circuit)]}
        else:
            self.assertEqual(role, "standalone")
            CHECK.save(directory / "claimRelation.zkir", {"instructions": ["standalone"]})
            manifest = {**target, "schemaVersion": 4, "roles": [role], "contracts": [],
                        "circuits": [{"name": "claimRelation", "file": "claimRelation.zkir"}],
                        "artifacts": [{"role": role, "file": "claimRelation.zkir"}]}
        CHECK.save(directory / "noctium.json", manifest)

    def test_separate_ledger_manifest_and_auxiliary_circuit(self):
        self.assertEqual([role for role, _ in self.calls], ["ledger", "standalone"])
        self.assertFalse(self.calls[1][1].exists())
        self.assertEqual(set(self.files), set(CHECK.ARTIFACTS))
        self.assertEqual(self.manifest["roles"], ["ledger"])
        self.assertEqual({item["role"] for item in self.manifest["artifacts"]}, {"ledger"})
        self.assertNotIn("claimRelation.zkir", [item["file"] for item in self.manifest["artifacts"]])
        (self.artifacts / "other.zkir").touch()
        with self.assertRaisesRegex(AssertionError, "artifact_inventory_mismatch"):
            CHECK.artifact_digests(self.directory)

    def test_rejects_unbound_and_mixed_emissions(self):
        metadata = self.artifacts / "noctium.json"
        profile = self.artifacts / "target-profile.json"
        for change, reason in [
            ({"schemaVersion": 3}, "unsupported_manifest_schema"),
            ({"roles": ["ledger", "standalone"]}, "combined_emission"),
        ]:
            CHECK.save(metadata, {**self.manifest, **change})
            with self.assertRaisesRegex(ValueError, reason):
                CHECK.check_ledger(self.artifacts, profile)
        contract = self.manifest["contracts"][0]
        swapped = {**CONSTRUCTOR, "initializers": [
            {**row, "state": state} for row, state in zip(CONSTRUCTOR["initializers"], ("campaignId", "acceptedRoot"),
                                                          strict=True)]}
        for constructor in (None, {}, {"parameters": [], "initializers": []}, swapped,
                            {**CONSTRUCTOR, "mapInserts": [{}]}):
            CHECK.save(metadata, {**self.manifest, "contracts": [{**contract, "constructor": constructor}]})
            with self.assertRaisesRegex(AssertionError, "unexpected_ledger_operation"):
                CHECK.check_ledger(self.artifacts, profile)
        CHECK.save(metadata, self.manifest)
        circuit = self.artifacts / "PrivateClaim.claim.zkir"
        original = circuit.read_bytes()
        CHECK.save(circuit, {"instructions": ["weaker"]})
        with self.assertRaisesRegex(ValueError, "circuit_manifest_digest_mismatch"):
            CHECK.check_ledger(self.artifacts, profile)
        circuit.write_bytes(original)
        plan = self.artifacts / "PrivateClaim.claim.impact.json"
        changed = CHECK.json_file(plan)
        changed["circuit"]["file"] = "claimRelation.zkir"
        CHECK.save(plan, changed)
        with self.assertRaisesRegex(ValueError, "impact_manifest_digest_mismatch"):
            CHECK.check_ledger(self.artifacts, profile)
        self.manifest["contracts"][0]["entrypoints"][0]["nativePlanSha256"] = CHECK.sha(plan)
        CHECK.save(metadata, self.manifest)
        with self.assertRaisesRegex(AssertionError, "standalone_reference_in_ledger_plan"):
            CHECK.check_ledger(self.artifacts, profile)

    def prepare_fixture(self):
        drivers = {str(path.relative_to(ROOT)): CHECK.sha(path) for path in [
            DRIVER, DRIVER.with_name("check-private-claim-lowering.py"),
            DRIVER.with_name("check-source-operation-artifacts.py")]}
        source = {"files": drivers, "commit": "1" * 40, "tree": "2" * 40,
                  "sha256": CHECK.digest(CHECK.canonical(drivers)),
                  "profileSha256": self.files["target-profile.json"]}
        self.record = {"source": source, "artifacts": self.files, "modelSha256": "a" * 64,
                       "baseProofSha256": "b" * 64, "compilerSha256": "c" * 64,
                       "imports": [["proofs/test.olean", "d" * 64]]}
        tools = {"identity": {}, "root": "/fixture", "sha256": CHECK.digest(CHECK.canonical({}))}
        for filename in ("certificate.ndjson", "certificate-axioms.txt", "kernel-replay.txt"):
            (self.directory / filename).write_text(filename)
        for name, value in (("source_build", self.record), ("toolchain_measurement", tools),
                            ("make_certificate", None)):
            replacement = patch.object(CHECK, name, return_value=value)
            replacement.start()
            self.addCleanup(replacement.stop)
        return copy.deepcopy(CHECK.measurement(self.record, tools, CHECK.certificate_products(self.directory)))

    def prepare(self, trust):
        path = self.directory / "measurements.json"
        CHECK.save(path, trust)
        return CHECK.prepare(path, CHECK.sha(path), self.directory)

    def test_import_build_settings_and_product_bytes_are_required(self):
        trust = self.prepare_fixture()
        self.assertEqual(trust["libraryLeanArgs"], ["-j1"])
        for args in (None, [], ["-j2"]):
            altered = copy.deepcopy(trust)
            if args is None:
                del altered["libraryLeanArgs"]
            else:
                altered["libraryLeanArgs"] = args
            with self.assertRaisesRegex(AssertionError, "trusted_input_mismatch: libraryLeanArgs"):
                self.prepare(altered)
        altered = copy.deepcopy(trust)
        altered["importProducts"][0][1] = "0" * 64
        with self.assertRaisesRegex(AssertionError, "trusted_input_mismatch: importProducts"):
            self.prepare(altered)
        self.assertFalse((self.directory / "authority.json").exists())

    def test_build_applies_measured_options_to_the_archived_package(self):
        (self.directory / "lakefile.lean").write_bytes((ROOT / "lakefile.lean").read_bytes())
        config = self.directory / "PrivateClaimLake.lean"
        def inspect(command, source, env, *, timeout):
            self.assertEqual(command[1:4], ["-f", config.name, "build"])
            self.assertIn('  moreLeanArgs := #["-j1"]', config.read_text().splitlines())
        with patch.object(CHECK, "run", side_effect=inspect):
            CHECK.build_library(self.directory, "/fixture/lake", {})
        self.assertFalse(config.exists())
        self.assertEqual((self.directory / "lakefile.lean").read_bytes(), (ROOT / "lakefile.lean").read_bytes())

    def test_every_measured_input_and_product_must_reproduce(self):
        trust = self.prepare_fixture()
        for name in trust:
            with self.subTest(field=name):
                value = trust[name]
                changed = int(value) if isinstance(value, bool) else "crossed"
                if name == "toolchain":
                    changed = {**value, "identity": {"different": True}}
                with self.assertRaisesRegex(AssertionError, "trusted_input_mismatch|independent_measurement_mismatch"):
                    self.prepare({**trust, name: changed})
                self.assertFalse((self.directory / "authority.json").exists())
        with self.assertRaisesRegex(AssertionError, "independent_measurement_mismatch"):
            self.prepare({**trust, "unexpectedApproval": True})
        self.assertFalse(self.prepare(trust)["compiledContractVerified"])

    def test_crossed_and_missing_artifacts_at_both_boundaries(self):
        trust = self.prepare_fixture()
        authority = self.prepare(trust)
        for name in CHECK.ARTIFACTS:
            with self.subTest(file=name):
                forged = copy.deepcopy(trust)
                forged["artifactSha256"][name] = "0" * 64
                with self.assertRaisesRegex(AssertionError, "trusted_input_mismatch: artifactSha256"):
                    self.prepare(forged)
                with self.assertRaisesRegex(AssertionError, "trusted_artifact_mismatch|trusted_profile_mismatch"):
                    CHECK.check_authority_record({**authority, "trustInput": forged})
                incomplete = copy.deepcopy(authority)
                del incomplete["record"]["artifacts"][name]
                del incomplete["trustInput"]["artifactSha256"][name]
                with self.assertRaisesRegex(AssertionError, "artifact_inventory_mismatch"):
                    CHECK.check_authority_record(incomplete)


if __name__ == "__main__":
    unittest.main()
