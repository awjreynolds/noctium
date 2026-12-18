"""Offline controls for the trusted snapshot and supplemental ledger review."""
import copy
import importlib.util
import json
from pathlib import Path
import runpy
import tempfile
import unittest
from unittest.mock import Mock, patch

HERE = Path(__file__).resolve().parent
SPEC = importlib.util.spec_from_file_location(
    "private_claim_ledger_review", HERE.parent / "scripts/proofs/review-private-claim-ledger.py"
)
REVIEW = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(REVIEW)
ART = REVIEW.ARTIFACT
FIXTURES = runpy.run_path(str(HERE / "test_foundation_source_profile.py"))


class PublicRecordTests(unittest.TestCase):
    def test_record_links_reviewed_source_and_ledger_without_release_approval(self):
        path = HERE.parent / "docs/development/private-claim-ledger-review-2026-12-18.json"
        record = ART["json_file"](path)
        profile, _, target = REVIEW.FOUNDATION["profile_data"]()
        operation = next(item for item in profile["operations"] if item["operation"] == REVIEW.OPERATION)
        statement = record["statementIdentity"]
        self.assertEqual(record["operation"], REVIEW.OPERATION)
        self.assertEqual(record["ledgerSha256"], REVIEW.FOUNDATION["ARTIFACT_PINS"][REVIEW.OPERATION])
        self.assertEqual(record["targetProfileSha256"], target["sha256"])
        self.assertEqual(statement["modelSha256"], REVIEW.FOUNDATION["model_pin"](operation))
        self.assertEqual(statement["proofExportSha256"], REVIEW.FOUNDATION["PROOF_EXPORT_PINS"][REVIEW.OPERATION])
        self.assertEqual(statement["sourceSha256"], REVIEW.FOUNDATION["SOURCE_PINS"][REVIEW.OPERATION])
        self.assertEqual(record["sourceProofs"], {key: operation[key + "Proof"] for key in ("functional", "privacy")})
        self.assertEqual(record["openFoundationRequirements"], [item["name"] for item in profile["openRequirements"]])
        self.assertIs(record["releaseApproved"], False)
        self.assertIs(record["compiledContractVerified"], False)
        self.assertIs(record["artifactAudit"]["deployedIdentityAuthenticated"], False)
        self.assertNotRegex(path.read_text(), r'"/|build/experiments|toolchainRoot|trustInput"|privateInvocationInputs"')


class TrustedSnapshotTests(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name)
        self.original = self.root / "original"
        self.original.mkdir()

        def put(name):
            path = self.original / name
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(name)
            return ART["sha"](path)

        put("source-identity.json")
        for name in ("certificate.ndjson", "certificate-axioms.txt", "kernel-replay.txt"):
            put(name)
        self.authority = {
            **ART["certificate_products"](self.original),
            "record": {
                "modelSha256": put("model.ndjson"), "baseProofSha256": put("base-proof-closure.ndjson"),
                "compilerSha256": put("source/.lake/build/bin/noctium"),
                "source": {"files": {}}, "artifacts": {}, "imports": [],
            },
        }

    def snapshot(self, name):
        return REVIEW.DEPLOYMENT["trusted_authority_snapshot"](
            self.authority, ART["canonical"](self.authority), self.original, self.root / name
        )

    def test_snapshot_retains_all_pinned_certificate_products(self):
        path = self.snapshot("snapshot")
        self.assertEqual(ART["certificate_products"](path.parent), ART["certificate_products"](self.original))
        (self.original / "kernel-replay.txt").write_text("replacement")
        self.assertEqual((path.parent / "kernel-replay.txt").read_text(), "kernel-replay.txt")

    def test_missing_changed_or_unpinned_logs_reject(self):
        for filename, field in (("certificate-axioms.txt", "certificateAxiomsSha256"),
                                ("kernel-replay.txt", "kernelReplaySha256")):
            with self.subTest(filename=filename):
                path = self.original / filename
                path.write_text("changed")
                with self.assertRaisesRegex(AssertionError, "external_input_pin_mismatch"):
                    self.snapshot("changed-" + filename)
                path.unlink()
                with self.assertRaises(FileNotFoundError):
                    self.snapshot("missing-" + filename)
                path.write_text(filename)
                with patch.dict(self.authority, {field: None}), self.assertRaisesRegex(
                    AssertionError, "missing_authority_product_pin"
                ):
                    self.snapshot("unpinned-" + filename)


class LedgerReviewTests(unittest.TestCase):
    def setUp(self):
        # Reuse the Foundation suite's synthetic ledger and frozen fixture pins.
        fixtures = FIXTURES["FoundationSourceProfileTests"]()
        fixtures.setUp()
        self.addCleanup(fixtures.doCleanups)
        reports, artifacts = fixtures.inputs()
        replacement = patch.object(REVIEW, "FOUNDATION", vars(FIXTURES["PROFILE"]))
        replacement.start()
        self.addCleanup(replacement.stop)
        self.report = reports[REVIEW.OPERATION]
        self.artifacts = artifacts[REVIEW.OPERATION]
        self.record = REVIEW.foundation_record(self.report, self.artifacts)
        self.exports = {key: self.record["statementIdentity"][key] for key in ("modelSha256", "proofExportSha256")}
        self.ledger = REVIEW.FOUNDATION["ARTIFACT_PINS"][REVIEW.OPERATION]
        self.pin = "a" * 64
        self.authority = {
            "build": {"sourcePolicy": ART["SOURCE_POLICY"], "nativePolicy": ART["NATIVE_POLICY"],
                      "sourceClosureSha256": "1" * 64, "compilerProductSha256": "2" * 64,
                      "sourceCommit": "3" * 40, "sourceTree": "4" * 40, "toolchainSha256": "5" * 64},
            "certificateSha256": "6" * 64,
            "record": {"source": {"files": dict(self.record["sourceFiles"])},
                       "modelSha256": "7" * 64, "baseProofSha256": "8" * 64,
                       "artifacts": {**self.ledger, "target-profile.json": fixtures.target["sha256"],
                                     "claimRelation.zkir": "9" * 64}},
        }
        self.audit = {
            "status": "exact-retained-artifact-bytes-and-scoped-privacy-checked",
            "externalAuthoritySha256": self.pin, "sourceCommit": "3" * 40, "sourceTree": "4" * 40,
            "toolchainSha256": "5" * 64, "observer": "successfulClaimPublicTranscriptV1",
            "axioms": list(REVIEW.FOUNDATION["APPROVED_AXIOMS"]),
            "retainedBytesKernelMatched": True, "externalAuthorityKernelMatched": True,
            "sourceFunctionalChecked": True, "sourcePrivacyChecked": True, "nativePrivacyChecked": True,
            "concreteBytePrivacyCompositionChecked": True, "concreteByteFunctionalPreservationChecked": True,
            "eligibleSourceCompletenessChecked": True, "reproduciblePublicBuildChecked": True,
            "exactArtifactByteBuildBindingVerified": True, "successfulValidExecutionsOnly": True,
            "hashAndNativeImplementationAgreementRequired": True, "finalBindingImplementationAgreementRequired": True,
            "specificationReviewVerified": False, "deployedIdentityAuthenticated": False,
            "compiledContractVerified": False, "privateInvocationInputsConsumed": False,
            "proofByteZeroKnowledgeProved": False, "bootstrapVerified": False,
        }

    def check(self):
        return REVIEW.correspondence(self.record, self.authority, self.pin, self.audit, self.exports)

    def test_separate_models_and_auxiliary_circuit_preserve_open_findings(self):
        original = copy.deepcopy(self.record)
        self.audit["hostPath"] = "/local/example"
        result = self.check()
        self.assertNotIn("/local/example", json.dumps(result))
        self.assertEqual(result["ledgerSha256"], self.ledger)
        self.assertNotIn("claimRelation.zkir", result["ledgerSha256"])
        self.assertNotEqual(result["artifactModelSha256"], result["statementIdentity"]["modelSha256"])
        self.assertEqual(len(result["openFoundationRoles"]), 5)
        self.assertEqual(len(result["openFoundationRequirements"]), 4)
        self.assertIs(result["releaseApproved"], False)
        self.assertIs(result["compiledContractVerified"], False)
        self.assertEqual(self.record, original)

    def test_crossed_source_and_native_identities_reject(self):
        products = self.authority["record"]
        for mapping, keys in [(products["source"]["files"], self.record["sourceFiles"]),
                              (products["artifacts"], [*self.ledger, "target-profile.json"]),
                              (self.authority["build"], ["sourcePolicy", "nativePolicy"]),
                              (self.exports, list(self.exports))]:
            for key in keys:
                with self.subTest(key=key), patch.dict(mapping, {key: "0" * 64}), self.assertRaises(ValueError):
                    self.check()

    def test_crossed_or_weakened_verification_rejects(self):
        for key, value in self.audit.items():
            changed = int(value) if isinstance(value, bool) else ["sorryAx"] if key == "axioms" else "changed"
            with self.subTest(key=key), patch.dict(self.audit, {key: changed}), self.assertRaises(ValueError):
                self.check()

    def test_source_exports_use_only_trusted_imports_and_both_registered_roles(self):
        source = REVIEW.SOURCE
        with (patch.dict(REVIEW.os.environ, {"LEAN_PATH": "/candidate/imports"}),
              patch.object(REVIEW.subprocess, "run", side_effect=[Mock(stdout=b"model"), Mock(stdout=b"proof")]) as run):
            exports = REVIEW.source_exports(Path("/snapshot"), Path("/toolchain"))
        self.assertEqual(exports, {"modelSha256": ART["digest"](b"model"), "proofExportSha256": ART["digest"](b"proof")})
        model, proof = run.call_args_list
        command = ["/toolchain/bin/leanexport", source["MODULE"], "--"]
        self.assertEqual(model.args[0], command + source["MODEL_ROOTS"] + source["OPERATION_ROOTS"] + source["AXIOMS"])
        self.assertEqual(proof.args[0], command + [source["NS"] + ".functional", source["NS"] + ".privacy"])
        for call in (model, proof):
            self.assertEqual(call.kwargs["cwd"], Path("/snapshot/source"))
            self.assertEqual(call.kwargs["env"]["LEAN_PATH"],
                             "/snapshot/proof-imports:/snapshot/source/.lake/build/lib/lean")

    def test_foundation_rechecks_report_and_artifact_bytes(self):
        data = self.report.read_bytes()
        report = json.loads(data)
        for key, value in (("operation", "BoundedScalars.apply"), ("trustedModelSha256", "0" * 64),
                           ("compiledContractVerified", True)):
            self.report.write_text(json.dumps({**report, key: value}))
            with self.subTest(key=key), self.assertRaises(ValueError):
                REVIEW.foundation_record(self.report, self.artifacts)
        self.report.write_bytes(data)
        for name in self.ledger:
            path = self.artifacts / name
            original = path.read_bytes()
            path.write_bytes(original + b" ")
            with self.subTest(name=name), self.assertRaises(ValueError):
                REVIEW.foundation_record(self.report, self.artifacts)
            path.write_bytes(original)

    def manifest(self, pin):
        return {"schemaVersion": 1, "externalAuthoritySha256": pin, "sourceCommit": "3" * 40,
                "sourceTree": "4" * 40, "certificateSha256": "6" * 64,
                "privateInvocationInputsConsumed": False, "compiledContractVerified": False}

    def test_candidate_manifest_requires_exact_public_build_claims(self):
        path = self.artifacts.parent / "manifest.json"
        original = self.manifest(self.pin)
        encoded = ART["canonical"](original)
        path.write_bytes(encoded)
        self.assertEqual(REVIEW.candidate_manifest(path, self.authority, self.pin), encoded)
        for key, value in original.items():
            changed = not value if type(value) is bool else True if key == "schemaVersion" else "0" * len(value)
            for mutation in ({**original, key: changed}, {k: v for k, v in original.items() if k != key}):
                ART["save"](path, mutation)
                with self.subTest(key=key, missing=key not in mutation), self.assertRaisesRegex(
                    ValueError, "candidate_manifest_mismatch"
                ):
                    REVIEW.candidate_manifest(path, self.authority, self.pin)
        for data in (encoded + b" ", encoded.replace(b"{", b'{"schemaVersion":1,', 1),
                     ART["canonical"]({**original, "privateInvocationInputsConsumed": 0}),
                     ART["canonical"]({**original, "extra": "unexpected"})):
            path.write_bytes(data)
            with self.assertRaisesRegex(ValueError, "candidate_manifest_mismatch"):
                REVIEW.candidate_manifest(path, self.authority, self.pin)

    def test_previous_audit_never_substitutes_for_verify(self):
        bundle = self.artifacts.parent
        authority = bundle / "authority/authority.json"
        ART["save"](authority, self.authority)
        ART["save"](bundle / "audit.json", self.audit)
        ART["save"](bundle / "manifest.json", self.manifest(ART["sha"](authority)))
        with self.assertRaisesRegex(ValueError, "external_authority_pin_required"):
            REVIEW.review(authority, None, bundle, self.report)
        with self.assertRaisesRegex(ValueError, "separate_candidate_required"):
            REVIEW.review(authority, self.pin, authority.parent, self.report)
        with self.assertRaisesRegex(AssertionError, "external_input_pin_mismatch"):
            REVIEW.review(authority, self.pin, bundle, self.report)

        def refuse(snapshot, pin, candidate):
            self.assertEqual(pin, ART["sha"](authority))
            (bundle / "manifest.json").write_bytes(b"replaced")
            self.assertEqual(ART["json_file"](candidate / "manifest.json"), self.manifest(pin))
            self.assertFalse((candidate / "audit.json").exists())
            self.assertEqual((candidate / "certificate.ndjson").readlink(), bundle.resolve() / "certificate.ndjson")
            raise AssertionError("fresh_kernel_rejection")

        with (patch.dict(ART, check_authority_record=Mock(), verify=refuse),
              patch.dict(REVIEW.DEPLOYMENT, trusted_authority_snapshot=Mock(return_value=authority)),
              patch.object(REVIEW, "foundation_record", return_value=self.record),
              self.assertRaisesRegex(AssertionError, "fresh_kernel_rejection")):
            REVIEW.review(authority, ART["sha"](authority), bundle, self.report)
        self.assertEqual(ART["json_file"](bundle / "audit.json"), self.audit)


if __name__ == "__main__":
    unittest.main()
