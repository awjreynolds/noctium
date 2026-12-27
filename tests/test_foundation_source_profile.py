from contextlib import redirect_stderr, redirect_stdout
import copy
import hashlib
import importlib.util
import io
import json
from pathlib import Path
import sys
import tempfile
import unittest
from unittest.mock import patch


ROOT = Path(__file__).resolve().parents[1]
SCRIPT = ROOT / "scripts/proofs/check-foundation-source-profile.py"
SPEC = importlib.util.spec_from_file_location("foundation_source_profile", SCRIPT)
PROFILE = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(PROFILE)


def encoded(value):
    return json.dumps(value, sort_keys=True, separators=(",", ":")).encode()


class FoundationSourceProfileTests(unittest.TestCase):
    def setUp(self):
        self.temporary = tempfile.TemporaryDirectory()
        self.addCleanup(self.temporary.cleanup)
        self.root = Path(self.temporary.name)
        self.profile, _, self.target = PROFILE.profile_data()

    def operation_fixture(self, operation):
        directory = self.root / operation["operation"].replace(".", "-")
        directory.mkdir()
        contract = operation["contract"]
        entrypoint = operation["entrypoint"]
        circuit_name = f"{contract}.{entrypoint}.zkir"
        plan_name = f"{contract}.{entrypoint}.impact.json"
        target_bytes = (ROOT / self.profile["targetProfile"]["path"]).read_bytes()
        target_profile = json.loads(target_bytes)
        circuit = encoded({"version": {"major": 4, "minor": 0}, "inputs": [], "outputs": [],
                           "instructions": [{"op": "input"}], "do_communications_commitment": True})
        plan = encoded({"schemaVersion": 1, "contractName": contract, "entrypoint": entrypoint,
                        "nativeCircuitFile": circuit_name, "target": self.target["name"],
                        "targetProfile": target_profile, "circuit": {"name": operation["circuit"]}})
        manifest = encoded({
            "schemaVersion": 4, "roles": ["ledger"], "target": self.target["name"], "targetProfile": target_profile,
            "contracts": [{"name": contract,
                           "constructor": PROFILE.ARTIFACT_CHECKER["FOUNDATION_CONSTRUCTORS"][operation["operation"]],
                           "entrypoints": [{
                "name": entrypoint, "circuit": operation["circuit"],
                "nativeCircuitFile": circuit_name, "nativePlanFile": plan_name,
                "nativePlanSha256": hashlib.sha256(plan).hexdigest(),
                "nativeCircuitSha256": hashlib.sha256(circuit).hexdigest(),
            }]}],
            "artifacts": [{"file": circuit_name, "role": "ledger"},
                          {"file": plan_name, "role": "ledger"}],
        })
        (directory / "noctium.json").write_bytes(manifest)
        (directory / circuit_name).write_bytes(circuit)
        (directory / plan_name).write_bytes(plan)
        return directory

    def report_fixture(self, operation, artifacts):
        roles = PROFILE.expected_roles(operation)
        reference = json.loads((ROOT / "tests/bounded-scalars-audit-evidence.json").read_bytes())
        normalized = {r["role"]: r["policyNormalizedProposition"].replace(
            reference["policy"], operation["policy"]) for r in reference["roleRecords"]}
        role_records = [{
            "schemaVersion": 1, "role": identity["role"],
            "obligationDeclaration": identity["obligation"],
            "policyDeclaration": identity["policy"],
            "proofDeclaration": identity["proof"],
            "proposition": f"{identity['obligation']} {identity['policy']}",
            "policyNormalizedProposition": normalized[identity["role"]],
            "axioms": ["propext", "Classical.choice", "Quot.sound"],
        } for identity in roles]
        report = {
            "status": "source-functional-and-scoped-privacy-checked" if operation["operation"] == "PrivateClaim.claim" else "passed",
            "operation": operation["operation"],
            "trustedModelSha256": PROFILE.model_pin(operation),
            "proofExportSha256": PROFILE.PROOF_EXPORT_PINS[operation["operation"]],
            "targetProfile": {**self.target},
            "policy": operation["policy"],
            "functionalProof": operation["functionalProof"],
            "privacyProof": operation["privacyProof"],
            "roleRecords": role_records,
            "axioms": ["propext", "Classical.choice", "Quot.sound"],
            "compiledContractVerified": False,
            "constructorCoveredByTheorem": False,
            "specificationReviewVerified": False,
            "sourceAuthorizationCorrespondenceProved": False,
            "remainingGates": reference["remainingGates"],
            "operationArtifacts": PROFILE.ARTIFACT_CHECKER["bind_operation"](
                artifacts, ROOT / self.profile["targetProfile"]["path"],
                self.profile["targetProfile"]["sha256"], operation["contract"], operation["entrypoint"]),
        }
        report["sourceProofCoverage"] = [{
            "schemaVersion": 1, "kind": "source-proof-coverage", "contract": operation["contract"],
            "status": "covered", "sourceProofsRechecked": True,
            "binding": {"policyContract": "kernel-definitional-equality",
                        "entrypointIndex": "policy.subject.entrypoint.val",
                        "rolePairing": "kernel-definitional-equality-of-full-AuditPolicy"},
            "invalidRegistrations": [], "nativeVerification": False, "deployedVerification": False,
            "entrypoints": [{"entrypoint": operation["entrypoint"], "index": 0,
                             "status": "covered", "policyPairing": "matched",
                             "missingRoles": [], "ambiguousRoles": [], "mismatchedPolicyPairs": [],
                             "compatiblePolicyPairs": [{"functionalPolicy": operation["policy"],
                                                        "privacyPolicy": operation["policy"]}],
                             "roles": [{"role": identity["role"], "status": "covered",
                                        "duplicateRegistrationCount": 0,
                                        "registrations": [{"policy": identity["policy"],
                                                           "proof": identity["proof"]}]}
                                       for identity in roles]}],
        }]
        report["selectedOperations"] = [operation["operation"]]
        if operation["operation"] == "PrivateClaim.claim":
            report.update(schemaVersion=1, externalModelPinChecked=True,
                          sourceFunctionalChecked=True, sourcePrivacyChecked=True)
            report["specification"] = dict(self.profile["privacyObservation"])
        else:
            report["scope"] = operation["operation"]
            report["operationSubjectCheckedByKernel"] = True
            report["externalModelRoots"] = PROFILE.BOUNDED_CHECKER["MODEL_ROOTS"]
            report["reviewedModelRevision"] = PROFILE.BOUNDED_CHECKER["REVIEWED_MODEL_REVISION"]
            report["byteStableAuditReport"] = True
            report["rejections"] = reference["rejections"]
            report["privacyObservation"] = dict(self.profile["privacyObservation"])
            report["targetProfile"]["path"] = self.profile["targetProfile"]["path"]
        return report

    def inputs(self):
        reports = {}
        artifacts = {}
        for operation in self.profile["operations"]:
            artifacts[operation["operation"]] = self.operation_fixture(operation)
            report = self.report_fixture(operation, artifacts[operation["operation"]])
            report_path = self.root / (operation["operation"].replace(".", "-") + ".json")
            report_path.write_bytes(encoded(report))
            reports[operation["operation"]] = report_path
        # Only these synthetic inputs use test pins. Freeze before any mutations.
        fixture_pins = {name: {p.name: hashlib.sha256(p.read_bytes()).hexdigest()
                               for p in directory.iterdir()} for name, directory in artifacts.items()}
        replacement = patch.object(PROFILE, "ARTIFACT_PINS", fixture_pins)
        replacement.start()
        self.addCleanup(replacement.stop)
        return reports, artifacts

    def test_elaboration_replay_binds_each_entrypoint(self):
        reports, artifacts = self.inputs()
        result = PROFILE.run_profile(reports, artifacts)
        for operation in result["operations"]:
            role = next(row for row in operation["assuranceRoles"] if row["role"] == "elaboration")
            self.assertEqual(role["status"], "open")
            self.assertIsNone(role["dischargeEvidence"])
            name = operation["operation"]
            controls = (["rejects_bypassed_absence", "rejects_public_direction"] if name == "PrivateClaim.claim"
                        else ["rejects_swapped_visibility", "rejects_changed_total_guard", "rejects_added_return"])
            proofs = role["supplementaryEvidence"]
            self.assertEqual([item["proofDeclaration"].split(".")[-1] for item in proofs],
                             ["exact_declaration", "decision", *controls])
            retained = json.loads(PROFILE.ELABORATION[name]["report"].read_bytes())
            for item in proofs:
                theorem = retained["theorems"][item["proofDeclaration"]]
                self.assertEqual(item["proposition"], theorem["proposition"])
                self.assertEqual(item["kernelAxioms"], theorem["axioms"])
                self.assertEqual(item["modelSha256"], operation["modelSha256"])
                self.assertNotEqual(item["proofExportSha256"], operation["proofExportSha256"])
                self.assertIn(item["proofDeclaration"], PROFILE.render_text(result))
                self.assertTrue(set(item["kernelAxioms"]) <= set(PROFILE.APPROVED_AXIOMS))

    def test_elaboration_rejects_crossed_model_report_and_source(self):
        reports, artifacts = self.inputs()
        for name, spec in PROFILE.ELABORATION.items():
            for key in ("sourcePin", "reportPin"):
                with self.subTest(name=name, key=key), patch.dict(spec, {key: "0" * 64}):
                    with self.assertRaisesRegex(ValueError, "elaboration_identity_mismatch"):
                        PROFILE.run_profile(reports, artifacts)
            with self.assertRaisesRegex(ValueError, "elaboration_identity_mismatch"):
                PROFILE.elaboration_support(name, PROFILE.PROFILE_SHA256, "0" * 64)
        with patch.dict(PROFILE.ELABORATION, {"PrivateClaim.claim": PROFILE.ELABORATION["BoundedScalars.apply"]}):
            with self.assertRaisesRegex(ValueError, "elaboration_identity_mismatch"):
                PROFILE.run_profile(reports, artifacts)

    def test_accepts_both_actual_report_shapes_and_reports_open_evidence(self):
        reports, artifacts = self.inputs()
        evidence = PROFILE.run_profile(reports, artifacts)
        repeated = PROFILE.run_profile(reports, artifacts)
        self.assertEqual(evidence["status"], "source-evidence-checked")
        self.assertEqual([item["operation"] for item in evidence["operations"]],
                         PROFILE.EXPECTED_OPERATIONS)
        self.assertEqual(len(evidence["openRequirements"]), 8)
        self.assertIn("independent-review", {item["name"] for item in evidence["openRequirements"]})
        self.assertEqual(evidence["scope"]["excluded"], self.profile["excludedScope"])
        for operation in evidence["operations"]:
            registry = operation["registry"]
            self.assertEqual(registry["contract"] + "." + registry["entrypoint"], operation["operation"])
            self.assertEqual(registry["index"], 0)
            self.assertEqual(registry["manifestSha256"], operation["operationArtifacts"]["manifest"]["sha256"])
            declarations = [r["proofDeclaration"] for r in operation["proofRoles"]]
            axioms = [a for a in operation["assumptions"] if a["kind"] == "kernel-axiom"]
            self.assertEqual([a["origin"] for a in axioms], PROFILE.APPROVED_AXIOMS)
            self.assertTrue(all(a["usedBy"] == declarations for a in axioms))
            self.assertEqual(operation["statementIdentity"]["subject"],
                             operation["statementIdentity"]["policy"] + ".subject")
            self.assertEqual(operation["statementIdentity"]["profileSha256"], evidence["profileSha256"])
            self.assertEqual(operation["statementIdentity"]["modelSha256"], operation["modelSha256"])
            self.assertEqual([role["role"] for role in operation["assuranceRoles"]],
                             PROFILE.ASSURANCE_ROLE_NAMES)
            statuses = {role["role"]: role["status"] for role in operation["assuranceRoles"]}
            self.assertEqual(statuses["source-policy"], "checked")
            self.assertEqual(statuses["privacy"], "checked-within-admitted-fragment")
            self.assertEqual(statuses["artifact-bytes"], "checked")
            self.assertEqual(statuses["elaboration"], "open")
            self.assertEqual(statuses["native-soundness"], "open")
            self.assertEqual(statuses["native-completeness"], "open")
            self.assertEqual(statuses["abi-witness"], "open")
            self.assertEqual(statuses["deployed-identity"], "open")
            self.assertTrue(all(role.get("repairAction") for role in operation["assuranceRoles"]
                                if role["status"] == "open"))
            for premise in operation["assumptions"]:
                self.assertEqual(premise["schemaVersion"], 1)
                self.assertIn(premise["origin"], PROFILE.render_text(evidence))
                if premise["origin"].endswith(".enabled"):
                    self.assertEqual(premise["usedBy"], declarations[:1])
                if premise["kind"] == "observer":
                    self.assertEqual(premise["usedBy"], declarations[1:])
        self.assertEqual(PROFILE.render_json(evidence), PROFILE.render_json(repeated))
        self.assertEqual(PROFILE.render_text(evidence), PROFILE.render_text(repeated))

    def test_rejects_missing_reports_and_duplicate_profile_operations(self):
        reports, artifacts = self.inputs()
        with self.assertRaisesRegex(ValueError, "reports_scope_mismatch"):
            PROFILE.run_profile({"PrivateClaim.claim": reports["PrivateClaim.claim"]}, artifacts)

        duplicate = copy.deepcopy(self.profile)
        duplicate["operations"] = [duplicate["operations"][0], duplicate["operations"][0]]
        path = self.root / "duplicate-profile.json"
        path.write_bytes(encoded(duplicate))
        with patch.object(PROFILE, "PROFILE_PATH", path):
            with self.assertRaisesRegex(ValueError, "operation_set_mismatch"):
                PROFILE.profile_data()

    def test_cli_writes_json_for_the_same_text_evidence(self):
        reports, artifacts = self.inputs()
        evidence = PROFILE.run_profile(reports, artifacts)
        json_path = self.root / "report.json"
        arguments = [
            "check-foundation-source-profile.py",
            "--report", f"PrivateClaim.claim={reports['PrivateClaim.claim']}",
            "--artifacts", f"PrivateClaim.claim={artifacts['PrivateClaim.claim']}",
            "--report", f"BoundedScalars.apply={reports['BoundedScalars.apply']}",
            "--artifacts", f"BoundedScalars.apply={artifacts['BoundedScalars.apply']}",
            "--json-output", str(json_path), "--format", "text",
        ]
        output = io.StringIO()
        with patch.object(sys, "argv", arguments), redirect_stdout(output):
            self.assertEqual(PROFILE.main(), 0)
        self.assertEqual(output.getvalue(), PROFILE.render_text(evidence))
        self.assertEqual(json_path.read_text(encoding="utf-8"), PROFILE.render_json(evidence))

    def test_strict_policy_emits_the_same_evidence_and_all_repairs(self):
        reports, artifacts = self.inputs()
        args = [str(SCRIPT), "--format", "json"]
        for name in reversed(reports):
            args.extend(["--report", f"{name}={reports[name]}", "--artifacts", f"{name}={artifacts[name]}"])
        outputs = []
        for policy, expected in [("source-v1", 0), ("strict-v1", 1)]:
            out, err = io.StringIO(), io.StringIO()
            with patch.object(sys, "argv", args + ["--policy", policy]), redirect_stdout(out), redirect_stderr(err):
                self.assertEqual(PROFILE.main(), expected)
            outputs.append(out.getvalue())
            if expected == 0:
                self.assertEqual(err.getvalue(), "")
                continue
            lines = err.getvalue().splitlines()
            self.assertEqual(len(lines), 18)
            for name in reports:
                prefix = f"strict-v1 foundation-source-v1 midnight-ledger-10-zkir-4.0.0-rc.2 {name} "
                for spec in self.profile["assuranceRoles"]:
                    if spec["name"] not in ("source-policy", "privacy", "artifact-bytes"):
                        self.assertIn(prefix + spec["name"] + ": " + spec["repairAction"], lines)
                for item in self.profile["openRequirements"]:
                    self.assertIn(prefix + "foundation/" + item["name"] + ": " + item["requiredEvidence"], lines)
        self.assertEqual(outputs[0], outputs[1])

    def test_strict_policy_rejects_incomplete_inventory_and_missing_discharge(self):
        evidence = PROFILE.run_profile(*self.inputs())
        for key in ("operations", "assuranceRoles"):
            for mutation in ("remove", "duplicate", "swap"):
                altered = copy.deepcopy(evidence)
                items = altered[key] if key == "operations" else altered["operations"][0][key]
                if mutation == "remove":
                    items.pop()
                elif mutation == "duplicate":
                    items.append(items[0])
                else:
                    items.reverse()
                with self.subTest(key=key, mutation=mutation), self.assertRaisesRegex(ValueError, "strict-v1"):
                    PROFILE.strict_gaps(altered)
        evidence["operations"][0]["assuranceRoles"][0]["dischargeEvidence"] = None
        self.assertTrue(any("PrivateClaim.claim source-policy:" in gap for gap in PROFILE.strict_gaps(evidence)))

    def test_strict_policy_cannot_run_as_validation_only(self):
        args = [str(SCRIPT), "--validate-profile", "--policy", "strict-v1"]
        err = io.StringIO()
        with patch.object(sys, "argv", args), redirect_stderr(err):
            self.assertEqual(PROFILE.main(), 2)
        self.assertIn("cannot replace", err.getvalue())

    def test_cli_validates_pinned_profile_before_replay(self):
        arguments = ["check-foundation-source-profile.py", "--validate-profile"]
        with patch.object(sys, "argv", arguments):
            self.assertEqual(PROFILE.main(), 0)

        altered = self.root / "profile.json"
        altered.write_bytes(encoded(dict(self.profile, excludedScope=[])))
        stderr = io.StringIO()
        with patch.object(PROFILE, "PROFILE_PATH", altered), \
             patch.object(sys, "argv", arguments), redirect_stderr(stderr):
            self.assertEqual(PROFILE.main(), 1)
        self.assertIn("foundation_profile_pin_mismatch", stderr.getvalue())

    def test_rejects_a_target_outside_the_release_list(self):
        current = PROFILE.CURRENT_TARGET
        for change in ({"ledger": "10.1.0.0-rc.1"}, {"zkir": "4.0.0-rc.1"}, {"zkir_commit": "0" * 40}):
            with self.subTest(change=change), \
                    patch.object(PROFILE, "CURRENT_TARGET", current._replace(**change)):
                with self.assertRaisesRegex(ValueError, "foundation_profile_target_not_in_release_list"):
                    PROFILE.profile_data()

    def test_names_the_listed_target(self):
        listed = PROFILE.CURRENT_TARGET
        block = self.profile["targetProfile"]
        self.assertEqual((block["path"], block["name"], block["ledger"], block["zkir"]),
                         (listed.profile_path, listed.name, listed.ledger, listed.zkir))
        self.assertIn(f"ZKIR {listed.zkir} target", str(PROFILE.fail("X", "artifact")))

    def test_cli_rejects_duplicate_operation_arguments(self):
        reports, artifacts = self.inputs()
        arguments = [
            "check-foundation-source-profile.py",
            "--report", f"PrivateClaim.claim={reports['PrivateClaim.claim']}",
            "--report", f"PrivateClaim.claim={reports['PrivateClaim.claim']}",
            "--artifacts", f"PrivateClaim.claim={artifacts['PrivateClaim.claim']}",
            "--artifacts", f"BoundedScalars.apply={artifacts['BoundedScalars.apply']}",
        ]
        stderr = io.StringIO()
        with patch.object(sys, "argv", arguments), redirect_stderr(stderr):
            self.assertEqual(PROFILE.main(), 1)
        self.assertIn("reports_duplicate_operation:PrivateClaim.claim", stderr.getvalue())

    def test_bounded_artifact_pins_match_retained_native_identity(self):
        reference = json.loads((ROOT / "tests/bounded-scalars-audit-evidence.json").read_bytes())
        identity = reference["operationArtifacts"]
        files = [identity["manifest"], *identity["artifacts"]]
        self.assertEqual(PROFILE.ARTIFACT_PINS["BoundedScalars.apply"],
                         {item["file"]: item["sha256"] for item in files})

    def test_rejects_contradictory_registration(self):
        reports, artifacts = self.inputs()
        for operation, path in reports.items():
            original = json.loads(path.read_bytes())
            for name, mutate in (
                ("binding", lambda c, r: c.update(binding={})),
                ("invalid", lambda c, r: c.update(invalidRegistrations=[{"error": "forbidden_axiom"}])),
                ("native", lambda c, r: c.update(nativeVerification=True)),
                ("deployed", lambda c, r: c.update(deployedVerification=True)),
                ("missing", lambda c, r: r.update(missingRoles=["functional"])),
                ("ambiguous", lambda c, r: r.update(ambiguousRoles=["privacy"])),
                ("role order", lambda c, r: r["roles"].reverse()),
                ("crossed pair", lambda c, r: r["compatiblePolicyPairs"][0].update(privacyPolicy="Other.policy")),
                ("wrong proof", lambda c, r: r["roles"][1]["registrations"][0].update(proof="Other.privacy")),
            ):
                with self.subTest(operation=operation, name=name):
                    changed = copy.deepcopy(original)
                    coverage = changed["sourceProofCoverage"][0]
                    mutate(coverage, coverage["entrypoints"][0])
                    path.write_bytes(encoded(changed))
                    with self.assertRaisesRegex(ValueError, f"{operation}: foundation-source-v1: .*source_"):
                        PROFILE.run_profile(reports, artifacts)

            path.write_bytes(encoded(original))

    def test_rejects_incomplete_registry_before_artifact_join(self):
        reports, artifacts = self.inputs()
        for name, path in artifacts.items():
            manifest = path / "noctium.json"
            original = json.loads(manifest.read_bytes())
            item = original["contracts"][0]["entrypoints"][0]
            extra = dict(item, name="generatedAlias", nativeCircuitFile="extra.zkir",
                         nativePlanFile="extra.impact.json")
            cases = [
                (lambda m: m["contracts"].append({"name": "Other", "entrypoints": []}),
                 "contract_registry_mismatch"),
                (lambda m: m["contracts"][0].pop("constructor"), "unenrolled_constructor"),
                (lambda m: m["contracts"][0]["constructor"]["initializers"].append({}), "unenrolled_constructor"),
                (lambda m: m.update(circuits=[{"name": "generic"}]), "unenrolled_operation_inventory"),
                (lambda m: m["contracts"][0].update(entrypoints=[]), "entrypoint_registry_mismatch"),
                (lambda m: m["contracts"][0]["entrypoints"].append(item), "duplicate_entrypoint_name"),
                (lambda m: m["contracts"][0]["entrypoints"].append(extra), "entrypoint_registry_mismatch"),
                (lambda m: m["artifacts"].append({"role": "ledger", "file": "orphan.zkir"}),
                 "ledger_inventory_mismatch"),
            ]
            for mutate, reason in cases:
                with self.subTest(name=name, reason=reason):
                    changed = copy.deepcopy(original)
                    mutate(changed)
                    manifest.write_bytes(encoded(changed))
                    with self.assertRaisesRegex(ValueError, reason):
                        PROFILE.run_profile(reports, artifacts)
            manifest.write_bytes(encoded(original))

    def test_rejects_self_consistent_forged_native_pair(self):
        reports, artifacts = self.inputs()
        for operation in self.profile["operations"]:
            name = operation["operation"]
            directory = artifacts[name]
            circuit = directory / (name + ".zkir")
            manifest = directory / "noctium.json"
            files = [circuit, manifest, reports[name]]
            initial = [path.read_bytes() for path in files]
            circuit.write_bytes(encoded({"instructions": []}))
            # Recompute every digest in the manifest and the report against the changed file.
            forged = json.loads(manifest.read_bytes())
            forged["contracts"][0]["entrypoints"][0]["nativeCircuitSha256"] = hashlib.sha256(
                circuit.read_bytes()).hexdigest()
            manifest.write_bytes(encoded(forged))
            reports[name].write_bytes(encoded(self.report_fixture(operation, directory)))
            with self.assertRaisesRegex(ValueError, "unreviewed_native_identity"):
                PROFILE.run_profile(reports, artifacts)
            for path, original in zip(files, initial, strict=True):
                path.write_bytes(original)

    def test_rejects_changed_source_or_exclusions(self):
        reports, artifacts = self.inputs()
        PROFILE.run_profile(reports, artifacts)
        with patch.dict(PROFILE.SOURCE_PINS["PrivateClaim.claim"], {"examples/PrivateClaim.lean": "0" * 64}):
            with self.assertRaisesRegex(ValueError, "reviewed_source_mismatch"):
                PROFILE.run_profile(reports, artifacts)
        altered = self.root / "profile.json"
        altered.write_bytes(encoded(dict(self.profile, excludedScope=[])))
        with patch.object(PROFILE, "PROFILE_PATH", altered):
            with self.assertRaisesRegex(ValueError, "foundation_profile_pin_mismatch"):
                PROFILE.run_profile(reports, artifacts)

    def test_rejects_altered_observation_scope(self):
        reports, artifacts = self.inputs()
        for name, report_path in reports.items():
            original = json.loads(report_path.read_text())
            changed = copy.deepcopy(original)
            observation_key = "specification" if name == "PrivateClaim.claim" else "privacyObservation"
            changed[observation_key]["privacyScope"] = "all source and native executions"
            report_path.write_bytes(encoded(changed))
            with self.subTest(operation=name):
                with self.assertRaisesRegex(ValueError, r"privacy_observation_mismatch:privacyScope"):
                    PROFILE.run_profile(reports, artifacts)
            report_path.write_bytes(encoded(original))

    def test_rejects_erased_dependencies_and_weakened_roles(self):
        reports, artifacts = self.inputs()
        for name, path in reports.items():
            original = json.loads(path.read_bytes())
            policy = original["policy"]
            cases = [
                (lambda r: r.update(proofExportSha256=""), "invalid_proof_export_digest"),
                (lambda r: r.update(proofExportSha256="0" * 64), "unreviewed_proof_export"),
                (lambda r: r["roleRecords"][0]["axioms"].pop(), "functional_axiom_provenance_mismatch"),
                (lambda r: r["roleRecords"][1]["axioms"].append("Forbidden"), "privacy_axiom_provenance_mismatch"),
                (lambda r: r["roleRecords"][0].update(proofDeclaration=r["privacyProof"]),
                 "functional_role_identity_mismatch"),
                (lambda r: r["roleRecords"][1].update(proposition="True"), "privacy_role_identity_mismatch"),
                (lambda r: r["roleRecords"][0].update(policyNormalizedProposition=f"{policy}.subject → True"),
                 "functional_normalized_policy_mismatch"),
            ]
            for mutate, reason in cases:
                with self.subTest(name=name, reason=reason):
                    changed = copy.deepcopy(original)
                    mutate(changed)
                    path.write_bytes(encoded(changed))
                    with self.assertRaisesRegex(ValueError, reason):
                        PROFILE.run_profile(reports, artifacts)
            path.write_bytes(encoded(original))

    def test_rejects_private_claim_report_with_superseded_reviewed_exports(self):
        reports, artifacts = self.inputs()
        name = "PrivateClaim.claim"
        report_path = reports[name]
        report = json.loads(report_path.read_bytes())
        # The f70f7880 review records both exports under the same target and
        # source policy in docs/development/private-claim-model-review-2026-12-15.md.
        old_model = "a438a564143b83dd5b584a1c15fcae4060e2a8feefcc84cf12529afc9ddfab7e"
        old_proof = "ea76d0be327ee20976b89d218e4468e14132c988f864652514991894ee8907ce"
        for model, reason in (
            (old_model, "fixture_model_pin_mismatch"),
            (report["trustedModelSha256"], "unreviewed_proof_export"),
        ):
            changed = dict(report, trustedModelSha256=model, proofExportSha256=old_proof)
            report_path.write_bytes(encoded(changed))
            with (self.subTest(reason=reason),
                  self.assertRaisesRegex(ValueError, rf"PrivateClaim\.claim: .*{reason}")):
                PROFILE.run_profile(reports, artifacts)

    def test_rejects_bounded_scalars_report_with_superseded_model_pin(self):
        reports, artifacts = self.inputs()
        report_path = reports["BoundedScalars.apply"]
        report = json.loads(report_path.read_text())
        report["trustedModelSha256"] = "f570ba99a309ae2dd26d532a01ed38e98e2336c910e0fe634398cab0ae33c25e"
        report_path.write_bytes(encoded(report))
        with self.assertRaisesRegex(
            ValueError, r"BoundedScalars\.apply: .*fixture_model_pin_mismatch"
        ):
            PROFILE.run_profile(reports, artifacts)

    def test_rejects_missing_or_altered_report_provenance(self):
        reports, artifacts = self.inputs()
        for name, path in reports.items():
            original = json.loads(path.read_bytes())
            gates = original["remainingGates"]
            cases = [
                ("constructorCoveredByTheorem", "constructor_coverage_claim", [True, 0, "false"]),
                ("remainingGates", "source_remaining_gates_mismatch",
                 [[], gates[:-1], gates[::-1], gates + [gates[0]]]),
            ]
            if name == "PrivateClaim.claim":
                cases.append(("schemaVersion", "private_claim_report_schema_mismatch",
                              [True, 1.0, "1", 2]))
            else:
                roots = original["externalModelRoots"]
                errors = original["rejections"]
                cases.extend([
                    ("externalModelRoots", "bounded_scalars_model_roots_mismatch",
                     [roots[:-1], roots[::-1], roots + ["unreviewed"]]),
                    ("reviewedModelRevision", "bounded_scalars_model_revision_mismatch",
                     ["0" * 40, original["reviewedModelRevision"][:7]]),
                    ("byteStableAuditReport", "bounded_scalars_unstable_audit_report",
                     [False, 1, "true"]),
                    ("rejections", "bounded_scalars_rejections_mismatch",
                     [{}, dict(errors, missingRequestedPrivacyProof="unknown_proof: functional"),
                      dict(errors, substitutedProofRole="wrong_obligation: privacy"),
                      dict(errors, extra="unknown_proof: privacy")]),
                ])
            for field, reason, replacements in cases:
                for replacement in [None, *replacements]:
                    with self.subTest(operation=name, field=field, replacement=replacement):
                        altered = original.copy()
                        if replacement is None:
                            del altered[field]
                        else:
                            altered[field] = replacement
                        path.write_bytes(encoded(altered))
                        with self.assertRaisesRegex(ValueError, reason):
                            PROFILE.run_profile(reports, artifacts)
            path.write_bytes(encoded(original))

    def test_rejects_crossed_duplicate_observer_pin_and_artifact_evidence(self):
        reports, artifacts = self.inputs()
        private_path = reports["PrivateClaim.claim"]
        original = json.loads(private_path.read_text())
        cases = [
            (lambda value: value.update(operation="BoundedScalars.apply"), "crossed_source_operation"),
            (lambda value: value["roleRecords"].append(copy.deepcopy(value["roleRecords"][0])),
             "required_role_records_missing_or_duplicated"),
            (lambda value: value["specification"].update(publicObserver="altered"),
             "privacy_observation_mismatch:publicObserver"),
            (lambda value: value.update(trustedModelSha256="0" * 64), "fixture_model_pin_mismatch"),
            (lambda value: value["operationArtifacts"]["artifacts"][0].update(sha256="0" * 64),
             "reported_operation_artifact_identity_mismatch"),
        ]
        for mutate, error in cases:
            with self.subTest(error=error):
                candidate = copy.deepcopy(original)
                mutate(candidate)
                private_path.write_bytes(encoded(candidate))
                with self.assertRaisesRegex(ValueError, error):
                    PROFILE.run_profile(reports, artifacts)
        private_path.write_bytes(encoded(original))


if __name__ == "__main__":
    unittest.main()
