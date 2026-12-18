"""Check the join between ledger-only and combined PrivateClaim emissions."""
import copy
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
            "targetProfile": {"name": "midnight-ledger-9-zkir-3.2.1"},
            "guards": ["root", "campaign"],
        }
        self.combined = copy.deepcopy(self.ledger)
        self.combined["circuit"]["file"] = "claimRelation.zkir"
        self.call = b'{"instructions":[]}\n'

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
            for bad in (b'"slot":1,"slot":0', b'"slot":0.0', b'"slot":-0'):
                data = encode(plan).replace(b'"slot":0', bad)
                ledger = data if plan is self.ledger else encode(self.ledger)
                combined = data if plan is self.combined else encode(self.combined)
                with self.subTest(bad=bad, plan=plan), self.assertRaises(ValueError):
                    join(ledger, self.call, combined, self.call)
        for call in (b'{"instructions":[],"instructions":[]}', b'[]'):
            with self.subTest(call=call), self.assertRaises(ValueError):
                join(encode(self.ledger), call, encode(self.combined), call)

    def test_missing_or_nonobject_circuit_metadata_fails_closed(self):
        for bad in (None, [], {}, {"circuit": None}, {"circuit": []}):
            with self.subTest(bad=bad), self.assertRaisesRegex(ValueError, "circuit metadata"):
                join(encode(bad), self.call, encode(self.combined), self.call)
            with self.subTest(bad=bad), self.assertRaisesRegex(ValueError, "circuit metadata"):
                join(encode(self.ledger), self.call, encode(bad), self.call)


if __name__ == "__main__":
    unittest.main()
