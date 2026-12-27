import copy
import importlib.util
from pathlib import Path
import unittest


CHECKER = Path(__file__).resolve().parents[1] / "scripts/proofs/check-private-claim-audit.py"
SPEC = importlib.util.spec_from_file_location("private_claim_audit", CHECKER)
AUDIT = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(AUDIT)


def role(name, entry):
    return {"role": name, "status": "covered", "duplicateRegistrationCount": 0,
            "registrations": [{"policy": f"Fixture.{entry}.policy", "proof": f"Fixture.{entry}.{name}"}]}


def row(name, index):
    return {"entrypoint": name, "index": index, "status": "covered", "policyPairing": "matched",
            "missingRoles": [], "ambiguousRoles": [], "mismatchedPolicyPairs": [],
            "compatiblePolicyPairs": [{"functionalPolicy": f"Fixture.{name}.policy",
                                       "privacyPolicy": f"Fixture.{name}.policy"}],
            "roles": [role("functional", name), role("privacy", name)]}


def report(rows):
    return {"schemaVersion": 1, "kind": "source-proof-coverage", "contract": "PrivateClaim",
            "status": "covered", "sourceProofsRechecked": True, "entrypoints": rows,
            "binding": {"policyContract": "kernel-definitional-equality",
                        "entrypointIndex": "policy.subject.entrypoint.val",
                        "rolePairing": "kernel-definitional-equality-of-full-AuditPolicy"},
            "invalidRegistrations": [], "nativeVerification": False, "deployedVerification": False}


class PrivateClaimOperationCoverageTests(unittest.TestCase):
    def test_direct_report_checks_entire_normalized_statement(self):
        policy = AUDIT.NS + ".policy"
        for role in ("functional", "privacy"):
            proof = AUDIT.NS + "." + role
            obligation = "Fixture." + role
            record = dict(schemaVersion=1, role=role, obligationDeclaration=obligation,
                          policyDeclaration=policy, proofDeclaration=proof, axioms=["propext"],
                          proposition=f"{obligation} {policy}",
                          policyNormalizedProposition=AUDIT.normalized_statement(role, policy))
            result = dict(axioms=["propext"], roleRecords=[record])
            args = (result, f"{proof!r} depends on axioms: [propext]", [(role, obligation, proof)])
            AUDIT.validate_role_records(*args)
            for field in ("role", "obligationDeclaration", "policyDeclaration", "proofDeclaration", "proposition"):
                result["roleRecords"] = [{**record, field: "Other.decl"}]
                with self.subTest(role=role, field=field), self.assertRaisesRegex(AssertionError, "invalid .* role record"):
                    AUDIT.validate_role_records(*args)
            result["roleRecords"] = [record]
            record["policyNormalizedProposition"] = f"True ∨ {policy}.subject = {policy}.subject"
            with self.assertRaisesRegex(AssertionError, "invalid .* role record"):
                AUDIT.validate_role_records(*args)

    def setUp(self):
        self.metadata = {"contracts": [{"name": "PrivateClaim", "entrypoints": [
            {"name": "claim"}, {"name": "verify"}]}]}
        self.operations = AUDIT.expected_source_operations(self.metadata)
        self.coverage = [report([row("claim", 0), row("verify", 1)])]

    def test_accepts_both_compiler_selected_operations(self):
        self.assertEqual(AUDIT.validate_source_coverage(self.operations, self.coverage),
                         ["PrivateClaim.claim", "PrivateClaim.verify"])

    def test_contract_aliases_can_share_proofs_across_reports(self):
        alias = {**copy.deepcopy(self.coverage[0]), "contract": "QuotedClaim"}
        operations = self.operations + [("QuotedClaim", i, name) for _, i, name in self.operations]
        self.assertEqual(AUDIT.validate_source_coverage(operations, [*self.coverage, alias]),
                         ["PrivateClaim.claim", "PrivateClaim.verify", "QuotedClaim.claim", "QuotedClaim.verify"])

    def test_empty_contract_does_not_disappear_before_selection(self):
        contracts = [{"name": "PrivateClaim", "entrypoints": [{"name": "claim"}]},
                     {"name": "Other", "entrypoints": []}]
        with self.assertRaisesRegex(ValueError, "invalid_compiler_entrypoints: Other"):
            AUDIT.expected_source_operations({"contracts": contracts})

    def test_blank_names_and_noninteger_indices_cannot_form_a_matching_pair(self):
        for blank in ("", " \t\n"):
            for key in ("contract", "entrypoint"):
                with self.subTest(key=key, blank=blank):
                    meta = copy.deepcopy(self.metadata)
                    contract = meta["contracts"][0]
                    target = contract if key == "contract" else contract["entrypoints"][0]
                    target["name"] = blank
                    with self.assertRaisesRegex(ValueError, "invalid_compiler_"):
                        AUDIT.expected_source_operations(meta)
                    source = report([row("claim", 0)])
                    entry = source["entrypoints"][0]
                    (source if key == "contract" else entry)[key] = blank
                    operations = [(source["contract"], 0, entry["entrypoint"])]
                    with self.assertRaisesRegex(ValueError, "invalid_source_operation_identity"):
                        AUDIT.validate_source_coverage(operations, [source])
        for index in (False, 0.0, -1):
            with self.subTest(index=index), self.assertRaisesRegex(ValueError, "invalid_source_operation_identity"):
                AUDIT.validate_source_coverage([("PrivateClaim", index, "claim")], [report([row("claim", 0)])])

    def test_rejects_missing_or_extra_entrypoints(self):
        with self.assertRaisesRegex(ValueError, r"missing=\['verify'\]"):
            AUDIT.validate_source_coverage(self.operations, [report([row("claim", 0)])])
        with self.assertRaisesRegex(ValueError, r"extra=\['other'\]"):
            AUDIT.validate_source_coverage(self.operations, [report([row("claim", 0), row("other", 1)])])

    def test_rejects_duplicate_contract_reports(self):
        with self.assertRaisesRegex(ValueError, "duplicate_source_proof_coverage_report"):
            AUDIT.validate_source_coverage(self.operations, self.coverage * 2)

    def test_rejects_duplicate_entrypoint_rows(self):
        rows = [row("claim", 0), row("verify", 1), row("verify", 1)]
        with self.assertRaisesRegex(ValueError, "duplicate_source_proof_entrypoint"):
            AUDIT.validate_source_coverage(self.operations, [report(rows)])

    def test_rejects_missing_and_duplicate_roles(self):
        missing = copy.deepcopy(self.coverage)
        missing[0]["entrypoints"][1]["roles"].pop()
        with self.assertRaisesRegex(ValueError, "missing_source_proof_role: PrivateClaim.verify.privacy"):
            AUDIT.validate_source_coverage(self.operations, missing)
        duplicate = copy.deepcopy(self.coverage)
        duplicate[0]["entrypoints"][1]["roles"][1]["duplicateRegistrationCount"] = 1
        with self.assertRaisesRegex(ValueError, "source_proof_role_not_unique_and_covered"):
            AUDIT.validate_source_coverage(self.operations, duplicate)
        reversed_roles = copy.deepcopy(self.coverage)
        reversed_roles[0]["entrypoints"][0]["roles"].reverse()
        with self.assertRaisesRegex(ValueError, "source_proof_role_order_mismatch"):
            AUDIT.validate_source_coverage(self.operations, reversed_roles)

    def test_accepts_distinct_declaration_names_for_compatible_policies(self):
        claim = self.coverage[0]["entrypoints"][0]
        claim["roles"][1]["registrations"][0]["policy"] = "Fixture.alias"
        claim["compatiblePolicyPairs"][0]["privacyPolicy"] = "Fixture.alias"
        self.assertEqual(AUDIT.validate_source_coverage(self.operations, self.coverage),
                         ["PrivateClaim.claim", "PrivateClaim.verify"])

    def test_rejects_inconsistent_or_malformed_coverage(self):
        report = "invalid_source_proof_coverage_report"
        index = "source_proof_coverage_index_mismatch"
        incomplete = "source_proof_coverage_incomplete"
        pair = "source_policy_pair_mismatch"
        role = "source_proof_role_not_unique_and_covered"
        registration = "invalid_source_registration"
        AUDIT.validate_source_coverage(self.operations, self.coverage)
        cases = [
            ("kind", lambda c, r, f: c.update(kind="other"), report),
            ("status", lambda c, r, f: c.update(status="missing"), report),
            ("numeric recheck", lambda c, r, f: c.update(sourceProofsRechecked=1), report),
            ("numeric native", lambda c, r, f: c.update(nativeVerification=0), report),
            ("pairing", lambda c, r, f: r.update(policyPairing="unmatched"), incomplete),
            ("schema", lambda c, r, f: c.update(schemaVersion=True), report),
            ("float schema", lambda c, r, f: c.update(schemaVersion=1.0), report),
            ("index", lambda c, r, f: r.update(index=False), index),
            ("float index", lambda c, r, f: r.update(index=0.0), index),
            (
                "invalid registration",
                lambda c, r, f: c.update(invalidRegistrations=[{"error": "forbidden_axiom"}]),
                report,
            ),
            ("binding omitted", lambda c, r, f: c.pop("binding"), report),
            (
                "binding changed",
                lambda c, r, f: c["binding"].update(policyContract="name-only"),
                report,
            ),
            ("native", lambda c, r, f: c.update(nativeVerification=True), report),
            ("deployed", lambda c, r, f: c.update(deployedVerification=0), report),
            ("missing", lambda c, r, f: r.update(missingRoles=["privacy"]), incomplete),
            ("ambiguous", lambda c, r, f: r.update(ambiguousRoles=["functional"]), incomplete),
            (
                "mismatched",
                lambda c, r, f: r.update(mismatchedPolicyPairs=r["compatiblePolicyPairs"]),
                incomplete,
            ),
            ("no pair", lambda c, r, f: r.update(compatiblePolicyPairs=[]), pair),
            (
                "two pairs",
                lambda c, r, f: r["compatiblePolicyPairs"].extend(r["compatiblePolicyPairs"]),
                pair,
            ),
            (
                "crossed pair",
                lambda c, r, f: r["compatiblePolicyPairs"][0].update(
                    functionalPolicy="Other.policy"
                ),
                pair,
            ),
            (
                "boolean duplicate count",
                lambda c, r, f: f.update(duplicateRegistrationCount=False),
                role,
            ),
            ("null registration", lambda c, r, f: f.update(registrations=[None]), registration),
            (
                "blank policy",
                lambda c, r, f: f["registrations"][0].update(policy=" "),
                registration,
            ),
            ("blank proof", lambda c, r, f: f["registrations"][0].update(proof=" "), registration),
            ("missing proof", lambda c, r, f: f["registrations"][0].pop("proof"), registration),
            ("proof type", lambda c, r, f: f["registrations"][0].update(proof=[]), registration),
            (
                "other role proof",
                lambda c, r, f: f["registrations"][0].update(proof="Fixture.claim.privacy"),
                "reused_source_proof: PrivateClaim.claim.privacy",
            ),
            (
                "other export proof",
                lambda c, r, f: f["registrations"][0].update(proof="Fixture.verify.functional"),
                "reused_source_proof: PrivateClaim.verify.functional",
            ),
            ("extra report field", lambda c, r, f: c.update(approved=True), report),
            ("extra row field", lambda c, r, f: r.update(approved=True), incomplete),
            ("extra role field", lambda c, r, f: f.update(approved=True), role),
            (
                "extra registration field",
                lambda c, r, f: f["registrations"][0].update(approved=True),
                registration,
            ),
        ]
        for name, mutate, text in cases:
            with self.subTest(name=name):
                changed = copy.deepcopy(self.coverage)
                claim = changed[0]["entrypoints"][0]
                mutate(changed[0], claim, claim["roles"][0])
                with self.assertRaisesRegex(ValueError, text):
                    AUDIT.validate_source_coverage(self.operations, changed)

    def test_selected_registration_requires_exact_proofs_policy_and_operation(self):
        selected = AUDIT.SELECTED
        claim = row("claim", 0)
        for item in claim["roles"]:
            item["registrations"] = [{"policy": selected["policy"], "proof": selected[item["role"] + "Proof"]}]
        claim["compatiblePolicyPairs"] = [{"functionalPolicy": selected["policy"], "privacyPolicy": selected["policy"]}]
        single = [report([claim])]
        operations = self.operations[:1]
        self.assertEqual(AUDIT.validate_selected_registration(selected, operations, single), ["PrivateClaim.claim"])
        for field in ("functionalProof", "privacyProof", "policy", "entrypoint", "operation"):
            with self.subTest(field=field), self.assertRaisesRegex(ValueError, "mismatch"):
                AUDIT.validate_selected_registration({**selected, field: "Other.decl"}, operations, single)
        with self.assertRaisesRegex(ValueError, "selected_operation_mismatch"):
            AUDIT.validate_selected_registration(selected, self.operations, self.coverage)

    def test_duplicate_wire_keys_rejected_before_join(self):
        with self.assertRaisesRegex(ValueError, "duplicate_json_key"):
            AUDIT.STRICT_JSON(b'{"row":{"index":false,"index":0}}', "coverage")

    def test_direct_role_schema_requires_an_integer(self):
        proof, policy = AUDIT.SELECTED["functionalProof"], AUDIT.SELECTED["policy"]
        roles = [("functional", AUDIT.FUNCTIONAL_OBLIGATION, proof)]
        record = {"schemaVersion": 1, "role": "functional",
                  "obligationDeclaration": AUDIT.FUNCTIONAL_OBLIGATION,
                  "proofDeclaration": proof, "policyDeclaration": policy,
                  "proposition": f"{AUDIT.FUNCTIONAL_OBLIGATION} {policy}",
                  "policyNormalizedProposition": f"Noctium.Verification.Correctness {policy}.subject",
                  "axioms": AUDIT.AXIOMS}
        result = {"roleRecords": [record], "axioms": AUDIT.AXIOMS}
        lean = f"{proof!r} depends on axioms: [{', '.join(AUDIT.AXIOMS)}]"
        AUDIT.validate_role_records(result, lean, roles)
        for schema in (True, 1.0):
            record["schemaVersion"] = schema
            with self.subTest(schema=schema), self.assertRaisesRegex(AssertionError, "invalid functional role"):
                AUDIT.validate_role_records(result, lean, roles)

    def test_rejects_duplicate_compiler_operations(self):
        duplicate = copy.deepcopy(self.metadata)
        duplicate["contracts"][0]["entrypoints"][1]["name"] = "claim"
        with self.assertRaisesRegex(ValueError, "duplicate_compiler_entrypoint"):
            AUDIT.expected_source_operations(duplicate)


if __name__ == "__main__":
    unittest.main()
