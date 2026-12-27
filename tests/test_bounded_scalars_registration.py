"""Check the BoundedScalars registration against its selected compiler inventory."""
from copy import deepcopy
import json
from pathlib import Path
import runpy
import unittest


ROOT = Path(__file__).resolve().parents[1]
PREFIX = "NOCTIUM_SOURCE_PROOF_COVERAGE "
OPERATION = "BoundedScalars.apply"
POLICY = "Noctium.BoundedScalarsVerification.policy"


def manifest():
    return {
        "contracts": [{"name": "BoundedScalars",
                       "constructor": {"parameters": [], "initializers": []},
                       "entrypoints": [{"name": "apply", "circuit": "boundedRelation"}]}],
        "circuits": [],
        "artifacts": [{"file": OPERATION + suffix, "role": "ledger"}
                      for suffix in (".zkir", ".impact.json")],
    }


def coverage():
    roles = [{"role": name, "status": "covered", "duplicateRegistrationCount": 0,
              "registrations": [{"policy": POLICY, "proof": f"Noctium.BoundedScalarsVerification.{name}"}]}
             for name in ("functional", "privacy")]
    return {
        "schemaVersion": 1, "kind": "source-proof-coverage",
        "contract": "BoundedScalars", "status": "covered",
        "binding": {"entrypointIndex": "policy.subject.entrypoint.val",
                    "policyContract": "kernel-definitional-equality",
                    "rolePairing": "kernel-definitional-equality-of-full-AuditPolicy"},
        "invalidRegistrations": [], "sourceProofsRechecked": True,
        "nativeVerification": False, "deployedVerification": False,
        "entrypoints": [{"entrypoint": "apply", "index": 0, "status": "covered", "roles": roles,
                         "missingRoles": [], "ambiguousRoles": [], "policyPairing": "matched",
                         "mismatchedPolicyPairs": [],
                         "compatiblePolicyPairs": [{"functionalPolicy": POLICY, "privacyPolicy": POLICY}]}],
    }


def encoded(record):
    return json.dumps(record, sort_keys=True).encode()


def line(record):
    return PREFIX + json.dumps(record, sort_keys=True) + "\n"


class BoundedScalarsRegistrationTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.report = runpy.run_path(str(ROOT / "scripts/proofs/report-bounded-scalars.py"))
        cls.audit = cls.report["SOURCE"]

    def test_emit_and_join_exact_coverage(self):
        self.assertIn("#noctium_source_proof_coverage BoundedScalars\n", self.audit["TARGET_CHECK"])
        output = "unrelated diagnostic\n" + line(coverage())
        first = self.audit["source_registration"](encoded(manifest()), output)
        second = self.audit["source_registration"](encoded(manifest()), output)
        self.assertEqual(first, {"selectedOperations": [OPERATION], "sourceProofCoverage": [coverage()]})
        self.assertEqual(encoded(first), encoded(second))
        foundation = self.report["FOUNDATION"]
        operation = foundation["profile_data"]()[0]["operations"][1]
        foundation["validate_registration"](operation, first)

    def test_missing_duplicate_or_malformed_wire_evidence(self):
        raw = encoded(manifest())
        output = line(coverage())
        for data, log, text in [
            (b"null", output, r"invalid_json_object:noctium\.json"),
            (b"[]", output, r"invalid_json_object:noctium\.json"),
            (
                raw,
                "",
                r"source_proof_coverage_contract_mismatch: missing=\['BoundedScalars'\], extra=\[\]",
            ),
            (
                raw,
                "warning: " + output,
                r"source_proof_coverage_contract_mismatch: missing=\['BoundedScalars'\], extra=\[\]",
            ),
            (raw, output * 2, "duplicate_source_proof_coverage_report: BoundedScalars"),
            (raw, PREFIX + "[]", "invalid_json_object:coverage"),
            (
                raw,
                output.replace('"index": 0', '"index": false, "index": 0'),
                "duplicate_json_key:coverage:index",
            ),
            (
                raw.replace(b'"apply"', b'"other", "name": "apply"'),
                output,
                r"duplicate_json_key:noctium\.json:name",
            ),
        ]:
            with self.subTest(manifest=data, output=log), self.assertRaisesRegex(ValueError, text):
                self.audit["source_registration"](data, log)

    def test_extra_or_crossed_compiler_inventory(self):
        for label, mutate, text in [
            (
                "no contracted entry",
                lambda m, c, e: c.update(entrypoints=[]),
                r"entrypoint_registry_mismatch:\[\]",
            ),
            (
                "alias",
                lambda m, c, e: c["entrypoints"].append({**e, "name": "alias"}),
                r"entrypoint_registry_mismatch:\['alias', 'apply'\]",
            ),
            (
                "empty contract",
                lambda m, c, e: m["contracts"].append({"name": "Other", "entrypoints": []}),
                r"contract_registry_mismatch:\['BoundedScalars', 'Other'\]",
            ),
            ("absent constructor", lambda m, c, e: c.pop("constructor"), "unenrolled_constructor"),
            ("malformed constructor", lambda m, c, e: c.update(constructor={}), "unenrolled_constructor"),
            (
                "constructor input",
                lambda m, c, e: c["constructor"]["parameters"].append({"name": "owner"}),
                "unenrolled_constructor",
            ),
            (
                "constructor effect",
                lambda m, c, e: c["constructor"].update(mapInserts=[{}]),
                "unenrolled_constructor",
            ),
            (
                "other relation",
                lambda m, c, e: e.update(circuit="claimRelation"),
                "selected_circuit_identity_mismatch",
            ),
            ("circuit", lambda m, c, e: m.update(circuits=[{}]), "unenrolled_operation_inventory"),
            (
                "witness",
                lambda m, c, e: m.update(hostWitnessPlans=[{}]),
                "unenrolled_operation_inventory",
            ),
            (
                "control",
                lambda m, c, e: m.update(hostControlPlans=[{}]),
                "unenrolled_operation_inventory",
            ),
            (
                "missing plan",
                lambda m, c, e: m["artifacts"].pop(),
                r"ledger_inventory_mismatch:\['BoundedScalars\.apply\.zkir'\]",
            ),
            (
                "wrong role",
                lambda m, c, e: m["artifacts"][0].update(role="host"),
                r"ledger_inventory_mismatch:\['BoundedScalars\.apply\.impact\.json', 'BoundedScalars\.apply\.zkir'\]",
            ),
            (
                "duplicate circuit",
                lambda m, c, e: m["artifacts"].append(m["artifacts"][0]),
                "duplicate_artifact_file",
            ),
        ]:
            candidate = manifest()
            contract = candidate["contracts"][0]
            mutate(candidate, contract, contract["entrypoints"][0])
            with self.subTest(label=label), self.assertRaisesRegex(ValueError, text):
                self.audit["source_registration"](encoded(candidate), line(coverage()))

    def reject_readers(self, registration):
        identity = self.report["REFERENCE"]["operationArtifacts"]
        source = {"operationArtifacts": identity, **registration}
        with self.assertRaisesRegex(ValueError, "BoundedScalars.apply: foundation-source-v1"):
            self.report["assemble"](source, {}, identity)
        with self.assertRaisesRegex(ValueError, "BoundedScalars.apply: foundation-source-v1"):
            self.report["proof_profile"](source, {}, identity)

    def test_producer_and_both_renderers_reject_misregistration(self):
        for label, mutate, text in [
            (
                "unchecked",
                lambda c, r, p: c.update(sourceProofsRechecked=False),
                "invalid_source_proof_coverage_report: BoundedScalars",
            ),
            (
                "failed registration",
                lambda c, r, p: c.update(invalidRegistrations=[{"error": "forbidden_axiom"}]),
                "invalid_source_proof_coverage_report: BoundedScalars",
            ),
            (
                "other contract",
                lambda c, r, p: c.update(contract="PrivateClaim"),
                r"source_proof_coverage_contract_mismatch: missing=\['BoundedScalars'\], extra=\['PrivateClaim'\]",
            ),
            (
                "wrong operation",
                lambda c, r, p: r.update(entrypoint="claim"),
                r"source_proof_coverage_scope_mismatch: BoundedScalars: missing=\['apply'\], extra=\['claim'\]",
            ),
            (
                "boolean index",
                lambda c, r, p: r.update(index=False),
                r"source_proof_coverage_index_mismatch: BoundedScalars\.apply",
            ),
            (
                "missing role",
                lambda c, r, p: r["roles"].pop(),
                r"missing_source_proof_role: BoundedScalars\.apply\.privacy",
            ),
            (
                "reversed",
                lambda c, r, p: r["roles"].reverse(),
                r"source_proof_role_order_mismatch: BoundedScalars\.apply",
            ),
            (
                "reused theorem",
                lambda c, r, p: p.update(proof=r["roles"][0]["registrations"][0]["proof"]),
                r"reused_source_proof: BoundedScalars\.apply\.privacy",
            ),
            (
                "unknown theorem",
                lambda c, r, p: p.update(proof="Other.privacy"),
                "privacy_source_registration_mismatch",
            ),
            (
                "different policy",
                lambda c, r, p: (
                    p.update(policy="Other.policy"),
                    r["compatiblePolicyPairs"][0].update(privacyPolicy="Other.policy"),
                ),
                "privacy_source_registration_mismatch",
            ),
            (
                "forged native status",
                lambda c, r, p: c.update(nativeVerification=True),
                "invalid_source_proof_coverage_report: BoundedScalars",
            ),
        ]:
            c = coverage()
            entry = c["entrypoints"][0]
            mutate(c, entry, entry["roles"][1]["registrations"][0])
            with self.subTest(label=label):
                with self.assertRaisesRegex(ValueError, text):
                    self.audit["source_registration"](encoded(manifest()), line(c))
                self.reject_readers({"selectedOperations": [OPERATION], "sourceProofCoverage": [c]})

    def test_renderers_require_both_keys_and_the_original_operation(self):
        registration = self.audit["source_registration"](encoded(manifest()), line(coverage()))
        for key in registration:
            changed = deepcopy(registration)
            del changed[key]
            self.reject_readers(changed)
        self.reject_readers({**registration, "selectedOperations": ["PrivateClaim.claim"]})


if __name__ == "__main__":
    unittest.main()
