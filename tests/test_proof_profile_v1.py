import copy
from hashlib import sha256
import importlib.util
import json
from pathlib import Path
import runpy
import unittest


MODULE_PATH = Path(__file__).resolve().parents[1] / "scripts/proofs/proof-profile-v1.py"
ROOT = MODULE_PATH.parents[2]
SPEC = importlib.util.spec_from_file_location("proof_profile_v1", MODULE_PATH)
PROFILE = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(PROFILE)


def role(name, proof, obligation):
    policy = "Fixture.policy"
    return {
        "schemaVersion": 1,
        "role": name,
        "obligationDeclaration": obligation,
        "policyDeclaration": policy,
        "proofDeclaration": proof,
        "proposition": f"{obligation} {policy}",
        "policyNormalizedProposition": f"normalized {obligation} {policy}",
        "axioms": ["propext", "Quot.sound"],
    }


class ProofProfileV1Tests(unittest.TestCase):
    def setUp(self):
        self.expected = [
            {"role": "functional", "obligationDeclaration": "Fixture.Functional",
             "policyDeclaration": "Fixture.policy", "proofDeclaration": "Fixture.functional",
             "proposition": "Fixture.Functional Fixture.policy",
             "axioms": ["propext", "Quot.sound"]},
            {"role": "privacy", "obligationDeclaration": "Fixture.Privacy",
             "policyDeclaration": "Fixture.policy", "proofDeclaration": "Fixture.privacy",
             "proposition": "Fixture.Privacy Fixture.policy",
             "axioms": ["propext", "Quot.sound"]},
        ]
        self.roles = [role("functional", "Fixture.functional", "Fixture.Functional"),
                      role("privacy", "Fixture.privacy", "Fixture.Privacy")]
        self.profile = {"name": "fixture-target", "sha256": "a" * 64}
        self.provenance = {
            "sourceSha256": {"examples/Fixture.lean": "b" * 64},
            "modelSha256": "c" * 64,
            "proofExportSha256": "d" * 64,
            "artifactSha256": {"Fixture.zkir": "e" * 64},
            "relatedEvidenceSha256": {},
        }
        self.assumptions = [
            {"kind": "kernel-axiom", "identity": axiom, "status": "trusted-by-kernel",
             "description": "The checker reported this axiom in the proof closure.",
             "usedBy": ["Fixture.functional", "Fixture.privacy"]}
            for axiom in ("propext", "Quot.sound")
        ] + [{"kind": "application-policy", "identity": "Fixture.policy",
              "status": "premise", "description": "The application policy is externally reviewed.",
              "usedBy": ["Fixture.functional", "Fixture.privacy"]}]
        self.gates = [
            {"name": "source-proofs", "status": "checked",
             "evidence": "Both exact proof roles replayed against the pinned model.", "repairAction": None},
            {"name": "native-semantics", "status": "missing",
             "evidence": "No native soundness or completeness result exists.",
             "repairAction": "Prove native soundness and completeness for the emitted operation."},
        ]

    def build(self, **overrides):
        values = {
            "operation": "Fixture.run", "profile": self.profile, "role_records": self.roles,
            "expected_roles": self.expected, "provenance": self.provenance,
            "assumptions": self.assumptions, "gates": self.gates,
        }
        values.update(overrides)
        return PROFILE.build(**values)

    def test_json_and_markdown_render_same_deterministic_profile(self):
        first = self.build()
        second = self.build()
        self.assertEqual(PROFILE.render_json(first), PROFILE.render_json(second))
        self.assertIn("Fixture.functional", PROFILE.render_json(first))
        self.assertIn("Repair: Prove native soundness", PROFILE.render_markdown(first))
        self.assertEqual(first["operation"], "Fixture.run")
        self.assertEqual(first["profile"], self.profile)

    def test_rejects_missing_duplicate_and_swapped_roles(self):
        with self.assertRaisesRegex(ValueError, "role_set_mismatch"):
            self.build(role_records=self.roles[:1])
        with self.assertRaisesRegex(ValueError, "duplicate_role:privacy"):
            self.build(role_records=self.roles + [copy.deepcopy(self.roles[1])])
        swapped = copy.deepcopy(self.roles)
        swapped[0]["proofDeclaration"], swapped[1]["proofDeclaration"] = (
            swapped[1]["proofDeclaration"], swapped[0]["proofDeclaration"])
        with self.assertRaisesRegex(ValueError, "role_identity_mismatch:functional:proofDeclaration"):
            self.build(role_records=swapped)

    def test_rejects_mismatched_axioms_and_assumption_sets(self):
        changed = copy.deepcopy(self.roles)
        changed[0]["axioms"] = ["propext"]
        with self.assertRaisesRegex(ValueError, "role_identity_mismatch:functional:axioms"):
            self.build(role_records=changed)
        assumptions = copy.deepcopy(self.assumptions)
        assumptions.remove(next(item for item in assumptions
                                if item["kind"] == "kernel-axiom" and item["identity"] == "Quot.sound"))
        with self.assertRaisesRegex(ValueError, "kernel_axiom_assumption_mismatch"):
            self.build(assumptions=assumptions)

    def test_rejects_crossed_operation_or_profile_provenance(self):
        report = self.build()
        changed = copy.deepcopy(report)
        changed["operation"] = "Other.run"
        with self.assertRaisesRegex(ValueError, "crossed_role_provenance"):
            PROFILE.validate(changed, self.expected)
        changed = copy.deepcopy(report)
        changed["roles"][0]["provenance"]["profile"]["sha256"] = "f" * 64
        with self.assertRaisesRegex(ValueError, "crossed_role_provenance"):
            PROFILE.validate(changed, self.expected)

    def test_rejects_different_model_or_artifact_provenance_between_roles(self):
        for field, replacement in (("modelSha256", "9" * 64), ("artifactSha256", {"Other.zkir": "8" * 64})):
            with self.subTest(field=field):
                changed = copy.deepcopy(self.build())
                changed["roles"][1]["provenance"][field] = replacement
                with self.assertRaisesRegex(ValueError, "inconsistent_role_provenance"):
                    PROFILE.validate(changed, self.expected)

    def test_role_specific_model_and_proof_pins_remain_strict(self):
        expected = copy.deepcopy(self.expected)
        expected[0]["provenance"] = copy.deepcopy(self.provenance)
        expected[1]["provenance"] = copy.deepcopy(self.provenance)
        expected[1]["provenance"]["modelSha256"] = "9" * 64
        expected[1]["provenance"]["proofExportSha256"] = "8" * 64
        records = copy.deepcopy(self.roles)
        report = self.build(expected_roles=expected, role_records=records)
        self.assertEqual(report["roles"][0]["provenance"]["modelSha256"], "c" * 64)
        self.assertEqual(report["roles"][1]["provenance"]["modelSha256"], "9" * 64)
        self.assertIn("Role `privacy` model SHA-256 `" + "9" * 64 + "`",
                      PROFILE.render_markdown(report))
        PROFILE.validate(report, expected)

        changed = copy.deepcopy(report)
        changed["roles"][1]["provenance"]["proofExportSha256"] = "7" * 64
        with self.assertRaisesRegex(ValueError, "role_provenance_mismatch:privacy"):
            PROFILE.validate(changed, expected)

    def test_role_specific_provenance_must_be_expected_for_every_role(self):
        expected = copy.deepcopy(self.expected)
        expected[0]["provenance"] = copy.deepcopy(self.provenance)
        with self.assertRaisesRegex(ValueError, "partial_role_provenance_expectations"):
            self.build(expected_roles=expected)

    def test_missing_gate_requires_operation_specific_repair(self):
        changed = copy.deepcopy(self.gates)
        changed[1]["repairAction"] = ""
        with self.assertRaisesRegex(ValueError, "missing_gate_repair_action:native-semantics"):
            self.build(gates=changed)

    def test_both_operation_reporters_build_the_shared_contract(self):
        reference = json.loads((ROOT / "tests/bounded-scalars-audit-evidence.json").read_bytes())
        bounded = runpy.run_path(str(ROOT / "scripts/proofs/report-bounded-scalars.py"))
        registration = runpy.run_path(str(ROOT / "tests/test_bounded_scalars_registration.py"))
        source = dict(reference, roleRecords=copy.deepcopy(reference["roleRecords"]))
        source.update(operation="BoundedScalars.apply", trustedModelSha256="1" * 64,
                      selectedOperations=["BoundedScalars.apply"], sourceProofCoverage=[registration["coverage"]()],
                      proofExportSha256="2" * 64)
        operation_checker = runpy.run_path(str(ROOT / "scripts/proofs/check-bounded-scalars-operation.py"))
        report_globals = bounded["checked_operation_roles"].__globals__
        proposition_pins = report_globals["OPERATION_ROLE_PROPOSITION_SHA256"]
        self.assertEqual(proposition_pins["operation-soundness"],
                         "5888527107604248792af0e4a7b536da76c1b2089e0e2a18914c7f7f94638f0e")
        self.assertEqual(proposition_pins["operation-completeness"],
                         "e94fea0ca9172dbaf03267ddce6ea4cebbcd541dbaacb8621c73615e1e61e10d")
        self.assertEqual(bounded["OPERATION_PROOF_EXPORT_PIN"],
                         "6fdcc9f6e560b7d7cd8abadfa4d66926c1344640cf3d586385125ccb828459f9")
        inspected = operation_checker["parse_role_inspection"](
            operation_checker["SOUND"],
            f"{operation_checker['SOUND']} : checked proposition\n"
            f"'{operation_checker['SOUND']}' depends on axioms: "
            "[propext, Classical.choice, Quot.sound]\n",
        )
        self.assertEqual(inspected["axioms"], operation_checker["AXIOMS"])
        with self.assertRaisesRegex(AssertionError, "unexpected role axiom closure"):
            operation_checker["parse_role_inspection"](
                operation_checker["SOUND"],
                f"{operation_checker['SOUND']} : checked proposition\n"
                f"'{operation_checker['SOUND']}' depends on axioms: "
                "[propext, Classical.choice.{u}, Quot.sound.{u}]\n",
            )
        accepted = {"soundnessRole": operation_checker["SOUND"],
                    "completenessRole": operation_checker["COMPLETE"],
                    "soundnessProof": operation_checker["FIXTURE"] + ".soundness",
                    "completenessProof": operation_checker["FIXTURE"] + ".completeness",
                    "trustedModelSha256": bounded["OPERATION_PIN"],
                    "proofExportSha256": bounded["OPERATION_PROOF_EXPORT_PIN"],
                    "axioms": operation_checker["AXIOMS"]}
        operation_roles = []
        for role_name, declaration in (("operation-soundness", operation_checker["SOUND"]),
                                       ("operation-completeness", operation_checker["COMPLETE"])):
            proposition = f"{declaration} : checked proposition"
            proof = operation_checker["FIXTURE"] + (
                ".soundness" if role_name == "operation-soundness" else ".completeness")
            operation_roles.append({
                "schemaVersion": 1, "role": role_name, "obligationDeclaration": declaration,
                "policyDeclaration": "Noctium.BoundedScalarsVerification.policy",
                "proofDeclaration": proof, "proposition": proposition,
                "policyNormalizedProposition": proposition, "axioms": operation_checker["AXIOMS"],
            })
        report_globals["OPERATION_ROLE_PROPOSITION_SHA256"] = {
            role["role"]: sha256(role["proposition"].encode()).hexdigest()
            for role in operation_roles
        }
        binding = {
            "modelSha256": accepted["trustedModelSha256"],
            "proofExportSha256": accepted["proofExportSha256"],
            "soundnessWrapper": accepted["soundnessProof"],
            "completenessWrapper": accepted["completenessProof"],
        }
        binding["sha256"] = operation_checker["role_binding_digest"](
            operation_roles, binding["modelSha256"], binding["proofExportSha256"],
            binding["soundnessWrapper"], binding["completenessWrapper"])
        preservation = {"status": "passed", "trustedModelSha256": accepted["trustedModelSha256"],
                        "reports": {"accepted": accepted}, "roleRecords": operation_roles,
                        "roleBinding": binding}
        bounded_report = bounded["proof_profile"](
            source, preservation, reference["operationArtifacts"])
        self.assertEqual(bounded_report["operation"], "BoundedScalars.apply")
        self.assertEqual([item["role"] for item in bounded_report["roles"]], [
            "functional", "privacy", "operation-soundness", "operation-completeness",
        ])
        self.assertNotEqual(bounded_report["roles"][0]["provenance"]["modelSha256"],
                            bounded_report["roles"][2]["provenance"]["modelSha256"])
        self.assertEqual(bounded_report["roles"][2]["provenance"]["proofExportSha256"],
                         bounded["OPERATION_PROOF_EXPORT_PIN"])
        self.assertTrue(any(gate["name"] == "native-semantics" and gate["status"] == "missing"
                            for gate in bounded_report["gates"]))

        for field, change, text in (
            (
                "role",
                "operation-completeness",
                "operation_role_identity_mismatch:operation-soundness",
            ),
            ("proposition", "True", "missing_checked_operation_proposition:operation-soundness"),
        ):
            mutated = copy.deepcopy(preservation)
            mutated["roleRecords"][0][field] = change
            with self.subTest(operation_field=field), self.assertRaisesRegex(ValueError, text):
                bounded["checked_operation_roles"](mutated, accepted)
        mutated = copy.deepcopy(preservation)
        mutated["roleBinding"]["proofExportSha256"] = "0" * 64
        with self.assertRaisesRegex(ValueError, "operation_role_provenance_mismatch"):
            bounded["checked_operation_roles"](mutated, accepted)
        mutated = copy.deepcopy(preservation)
        mutated["reports"]["accepted"]["proofExportSha256"] = "0" * 64
        with self.assertRaisesRegex(ValueError, "operation_role_proof_export_pin_mismatch"):
            bounded["checked_operation_roles"](mutated, mutated["reports"]["accepted"])

        forged = copy.deepcopy(preservation)
        forged["roleRecords"][0]["proposition"] = f"{operation_checker['SOUND']} : True"
        forged["roleRecords"][0]["policyNormalizedProposition"] = forged["roleRecords"][0]["proposition"]
        forged["roleBinding"]["sha256"] = operation_checker["role_binding_digest"](
            forged["roleRecords"], forged["roleBinding"]["modelSha256"],
            forged["roleBinding"]["proofExportSha256"], forged["roleBinding"]["soundnessWrapper"],
            forged["roleBinding"]["completenessWrapper"])
        with self.assertRaisesRegex(ValueError, "operation_proposition_pin_mismatch:operation-soundness"):
            bounded["checked_operation_roles"](forged, accepted)

        forged["reports"]["accepted"]["proofExportSha256"] = "0" * 64
        forged["roleBinding"]["proofExportSha256"] = "0" * 64
        forged["roleBinding"]["sha256"] = operation_checker["role_binding_digest"](
            forged["roleRecords"], forged["roleBinding"]["modelSha256"], "0" * 64,
            forged["roleBinding"]["soundnessWrapper"], forged["roleBinding"]["completenessWrapper"])
        with self.assertRaisesRegex(ValueError, "operation_role_proof_export_pin_mismatch"):
            bounded["checked_operation_roles"](forged, forged["reports"]["accepted"])
        report_globals["OPERATION_ROLE_PROPOSITION_SHA256"] = proposition_pins

        private = runpy.run_path(str(ROOT / "scripts/proofs/check-private-claim-audit.py"))
        roles = []
        lean_axioms = []
        for role_name, obligation, proof in [
            ("functional", private["FUNCTIONAL_OBLIGATION"], "Noctium.PrivateClaimVerification.functional"),
            ("privacy", private["PRIVACY_OBLIGATION"], "Noctium.PrivateClaimVerification.privacy"),
        ]:
            role_record = role(role_name, proof, obligation)
            role_record["policyDeclaration"] = "Noctium.PrivateClaimVerification.policy"
            role_record["proposition"] = f"{obligation} Noctium.PrivateClaimVerification.policy"
            role_record["policyNormalizedProposition"] = f"normalized {role_record['proposition']}"
            role_record["axioms"] = ["propext", "Classical.choice", "Quot.sound"]
            roles.append(role_record)
            lean_axioms.append(f"'{proof}' depends on axioms: [propext, Classical.choice, Quot.sound]")
        private_source = {
            "roleRecords": roles,
            "operation": "PrivateClaim.claim",
            "trustedModelSha256": "5" * 64,
            "proofExportSha256": "6" * 64,
            "policy": "Noctium.PrivateClaimVerification.policy",
            "targetProfile": {"name": "midnight-ledger-10-zkir-4.0.0-rc.2"},
            # This mirrors the accepted audit report: observer fields live under
            # `specification` after the operation's non-observer details are elided.
            "specification": {
                "privacyDomain": "exact pinned functional invariant and precondition; invalid/ineligible attempts are not implied covered",
                "privacyScope": "successful-only-under-pinned-precondition",
                "publicEquivalence": "declared public inputs in declaration order, identical public state and EvalContext",
                "publicObserver": "source public outputs and final public LedgerState; errors only within selected scope",
                "releasePolicy": "none",
            },
        }
        private_report = private["build_proof_profile"](
            private_source, "\n".join(lean_axioms), "7" * 64, reference["operationArtifacts"])
        self.assertEqual(private_report["operation"], "PrivateClaim.claim")
        self.assertEqual(PROFILE.render_json(private_report), PROFILE.render_json(copy.deepcopy(private_report)))
        self.assertIn("finalized-ledger", {gate["name"] for gate in private_report["gates"]})
        observer = next(item for item in private_report["assumptions"]
                        if item["kind"] == "source-privacy-observer")
        self.assertIn(private_source["specification"]["publicObserver"], observer["description"])


if __name__ == "__main__":
    unittest.main()
