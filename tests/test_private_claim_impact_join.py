"""Check the join between ledger-only and combined PrivateClaim emissions."""
import ast
import copy
import hashlib
import json
from pathlib import Path
import runpy
import unittest


ROOT = Path(__file__).resolve().parents[1]
join = runpy.run_path(str(ROOT / "scripts/proofs/check-private-claim-state.py"))["join_impact_emissions"]


def encode(value):
    return json.dumps(value, separators=(",", ":")).encode()


class ImpactJoinTests(unittest.TestCase):
    def setUp(self):
        self.ledger = {
            "circuit": {"name": "claimRelation", "inputs": [{"name": "root"}]},
            "operations": [{"op": "index", "slot": 0, "pushPath": False}, {"op": "dup"}],
            "targetProfile": {"name": "midnight-ledger-10-zkir-4.0.0-rc.2"},
            "guards": ["root", "campaign"],
        }
        self.combined = copy.deepcopy(self.ledger)
        self.combined["circuit"]["file"] = "claimRelation.zkir"
        self.call = b'{"instructions":[]}\n'

    def test_mandatory_proof_checks_survive_optimization(self):
        for name in ("private-claim-lowering", "private-claim-state", "registration"):
            path = ROOT / f"scripts/proofs/check-{name}.py"
            with self.subTest(name=name):
                self.assertEqual([n.lineno for n in ast.walk(ast.parse(path.read_text()))
                                  if isinstance(n, ast.Assert)], [])
        path = ROOT / "scripts/proofs/check-private-claim-lowering.py"
        scope = {"__file__": str(path), "__name__": "optimized"}
        exec(compile(path.read_text(), str(path), "exec", optimize=1), scope)
        class Export:
            def read_text(self):
                return '{"in":1,"str":{"pre":0,"str":"unknown"}}\n{"axiom":{"name":1}}'
        with self.assertRaisesRegex(AssertionError, "unknown"):
            scope["exported_axioms"](Export())

    def test_native_samples_bind_both_artifacts_and_all_rejections(self):
        check = join.__globals__["check_native_samples"]
        names = ["slot", "path", "key", "value", "read", "opcode-group", "alignment", "storage"]
        mutations = [{"id": name, "nativeRelationRejected": True} for name in names]
        report = {"nativeVersion": "4.0.0-rc.2", "planSha256": hashlib.sha256(b"plan").hexdigest(),
                  "callSha256": hashlib.sha256(self.call).hexdigest(), "activity": [None] * 21,
                  "opcodeGroups": 21, "mutations": mutations, "allGroupsActive": True,
                  "partitionedOpcodeOrderPreserved": True, "exactSuccessor": True, "replayRejected": True,
                  "wrongConfiguredRootRejected": True, "wrongConfiguredCampaignRejected": True,
                  "presentFalseValueRejected": True, "unrelatedEntryPreserved": True,
                  "initialStateUnchanged": True, "emptyCommunicationCommitmentChecked": True}
        self.assertTrue(check(encode(report), b"plan", self.call))
        with self.assertRaisesRegex(json.JSONDecodeError, "Expecting value"):
            check(b"", b"plan", self.call)
        for change in ({"status": "failed"}, {"activity": []}, {"opcodeGroups": 0}, {"mutations": []},
                       {"mutations": mutations[:-1] + [mutations[0]]}, {"exactSuccessor": False},
                       {"planSha256": "other"}, {"callSha256": "other"}, {"nativeVersion": "other"}):
            reason = ("missing native claim mutation rejections" if "mutations" in change
                      else "invalid native claim samples or artifact identity")
            with self.subTest(change=change), self.assertRaisesRegex(ValueError, reason):
                check(encode({**report, **change}), b"plan", self.call)

    def test_preserves_combined_certificate_tree_and_allows_plan_formatting(self):
        combined = json.dumps(self.combined, sort_keys=True, indent=2).encode()
        plan, call = join(encode(self.ledger), self.call, combined, self.call)
        self.assertEqual(plan, self.combined)
        self.assertEqual(call, {"instructions": []})

    def test_call_bytes_must_match_even_when_the_tree_matches(self):
        for changed in (self.call.rstrip(), b'{"instructions":[1]}\n'):
            with self.subTest(changed=changed), self.assertRaisesRegex(ValueError, "call bytes"):
                join(encode(self.ledger), self.call, encode(self.combined), changed)

    def test_only_combined_requires_the_exact_standalone_file(self):
        for ledger, combined in (
            (self.ledger, self.ledger), (self.combined, self.combined),
            (self.combined, self.ledger),
        ):
            with self.subTest(ledger=ledger, combined=combined), self.assertRaisesRegex(ValueError, "file"):
                join(encode(ledger), self.call, encode(combined), self.call)
        for name in (None, "", "other.zkir", "./claimRelation.zkir"):
            self.combined["circuit"]["file"] = name
            with self.subTest(name=name), self.assertRaisesRegex(ValueError, "file"):
                join(encode(self.ledger), self.call, encode(self.combined), self.call)

    def test_all_other_fields_must_match_including_json_types_and_array_order(self):
        changes = (
            lambda plan: plan["operations"][0].update(slot=False),
            lambda plan: plan["operations"][0].update(pushPath=0),
            lambda plan: plan["operations"].reverse(),
            lambda plan: plan["guards"].reverse(),
            lambda plan: plan["circuit"]["inputs"][0].update(name="campaign"),
            lambda plan: plan["circuit"].update(extra=True),
            lambda plan: plan["targetProfile"].update(name="other"),
            lambda plan: plan.pop("targetProfile"),
            lambda plan: plan.update(file="claimRelation.zkir"),
        )
        for index, change in enumerate(changes):
            changed = copy.deepcopy(self.combined)
            change(changed)
            with self.subTest(index=index), self.assertRaisesRegex(ValueError, "plan differs"):
                join(encode(self.ledger), self.call, encode(changed), self.call)

    def test_strict_parser_rejects_duplicate_keys_and_number_aliases(self):
        for plan in (self.ledger, self.combined):
            for bad, text in ((b'"slot":1,"slot":0', "duplicate JSON key: slot"),
                              (b'"slot":0.0', r"unsupported non-integer JSON number: 0\.0"),
                              (b'"slot":-0', "unsupported non-natural JSON number: -0")):
                data = encode(plan).replace(b'"slot":0', bad)
                ledger = data if plan is self.ledger else encode(self.ledger)
                combined = data if plan is self.combined else encode(self.combined)
                with self.subTest(bad=bad, plan=plan), self.assertRaisesRegex(ValueError, text):
                    join(ledger, self.call, combined, self.call)
        for call, text in (
            (b'{"instructions":[],"instructions":[]}', "duplicate JSON key: instructions"),
            (b'[]', "expected PrivateClaim call object"),
        ):
            with self.subTest(call=call), self.assertRaisesRegex(ValueError, text):
                join(encode(self.ledger), call, encode(self.combined), call)

    def test_missing_or_nonobject_circuit_metadata_fails_closed(self):
        for bad in (None, [], {}, {"circuit": None}, {"circuit": []}):
            with self.subTest(bad=bad), self.assertRaisesRegex(ValueError, "circuit metadata"):
                join(encode(bad), self.call, encode(self.combined), self.call)
            with self.subTest(bad=bad), self.assertRaisesRegex(ValueError, "circuit metadata"):
                join(encode(self.ledger), self.call, encode(bad), self.call)


if __name__ == "__main__":
    unittest.main()
