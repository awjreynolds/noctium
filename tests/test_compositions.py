"""Check that the composition checker rejects altered inventories."""

import copy
import importlib.util
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest


ROOT = Path(__file__).resolve().parents[1]
SCRIPT = ROOT / "scripts/check-compositions.py"
spec = importlib.util.spec_from_file_location("check_compositions", SCRIPT)
checker = importlib.util.module_from_spec(spec)
spec.loader.exec_module(checker)

CLAIMS = [
    {
        "id": "store",
        "direction": "reverse",
        "scope": "entrypoint",
        "theorems": [{"name": "Noctium.store_sound", "premises": ["admitted : Scalar value"]}],
        "openPremises": [],
    },
    {
        "id": "store-witness",
        "direction": "forward",
        "scope": "entrypoint",
        "theorems": [{"name": "Noctium.store_witness", "premises": []}],
        "openPremises": ["producerProfile"],
    },
]
OWNERS = {"no casts": {"kind": "gap", "issue": 97, "reason": ""}}


def probe(ty, diagnostic=None, claims=(), context="stored"):
    return {
        "surface": "effect",
        "op": "write",
        "context": context,
        "target": "3.2.1",
        "combination": f"ty={ty}, state=cell {ty}",
        "diagnostic": diagnostic,
        "claims": list(claims),
        "shippedUnchanged": True,
    }


class CompositionTests(unittest.TestCase):
    def setUp(self):
        self.rows = [
            probe("Native", claims=["store", "store-witness"]),
            probe("Bool", claims=["store"]),
            probe("Bool", claims=["store"], context="guarded"),
            probe("Bytes32"),
            probe("JubjubPoint", "no casts"),
        ]
        self.document = copy.deepcopy(checker.build(CLAIMS, self.rows, OWNERS))

    def problems(self):
        return "\n".join(checker.check(self.document, CLAIMS, self.rows))

    def outcome(self, **fields):
        return next(
            outcome
            for outcome in self.document["rows"][0]["outcomes"]
            if all(outcome.get(name) == value for name, value in fields.items())
        )

    def test_generated_inventory_passes_and_expands_to_its_rows(self):
        self.assertEqual(self.problems(), "")

        def order(row):
            return json.dumps(row, sort_keys=True)

        self.assertEqual(
            sorted(checker.expand(self.document), key=order), sorted(self.rows, key=order)
        )

    def test_two_varying_types_expand_to_their_own_rows(self):
        pairs = [("Bool", "Bytes32"), ("Bytes32", "Bool"), ("Bool", "Bool"), ("Native", "Native")]
        rows = [{**probe("Native"), "combination": f"source={a}, target={b}"} for a, b in pairs]
        document = checker.build(CLAIMS, rows, {})
        self.assertEqual(checker.check(document, CLAIMS, rows), [])
        self.assertEqual(
            {row["combination"] for row in checker.expand(document)},
            {row["combination"] for row in rows},
        )

    def test_proof_status_by_direction(self):
        outcome = self.outcome(claims=["store", "store-witness"])
        self.assertEqual(outcome["proof"], {"reverse": "proved", "forward": "conditional"})
        self.assertEqual(
            self.outcome(claims=[])["proof"], {"reverse": "unproved", "forward": "unproved"}
        )
        self.assertEqual(
            self.document["summary"]["effect"],
            {"admitted": 4, "provedReverseOnly": 3, "refused": 1, "unproved": 1},
        )

    def test_new_admitted_combination_needs_a_row(self):
        self.rows.append(probe("OpaqueString"))
        self.assertIn("missing row: effect | write | stored", self.problems())

    def test_removed_combination(self):
        self.rows.pop(0)
        self.assertIn("row is no longer derived", self.problems())

    def test_duplicate_row(self):
        self.outcome(claims=[])["combinations"]["ty={T}, state=cell {T}"].append("Bytes32")
        self.assertIn("duplicate recorded row", self.problems())

    def test_conflicting_derived_rows(self):
        self.rows.append(probe("Bytes32", "no casts"))
        self.assertIn("duplicate derived row", self.problems())

    def test_stale_diagnostic(self):
        self.rows[-1] = probe("JubjubPoint", "curve casts are unavailable")
        self.assertIn("'no casts' is now 'curve casts are unavailable'", self.problems())

    def test_refusal_that_became_admitted(self):
        self.rows[-1] = probe("JubjubPoint")
        self.assertIn("'no casts' is now None", self.problems())

    def test_unproved_row_cannot_claim_a_theorem(self):
        self.outcome(claims=[])["claims"] = ["store"]
        self.assertIn("stale proof scope", self.problems())

    def test_unknown_claim_and_declaration(self):
        self.outcome(claims=[])["claims"] = ["invented"]
        self.document["claims"][0]["theorems"][0]["name"] = "Noctium.invented"
        problems = self.problems()
        self.assertIn("unknown claim: invented", problems)
        self.assertIn("unknown declaration: Noctium.invented", problems)

    def test_changed_premise(self):
        self.document["claims"][0]["theorems"][0]["premises"] = []
        self.assertIn("theorem premises differ", self.problems())

    def test_diagnostic_needs_an_owner_or_a_reason(self):
        item = self.document["diagnostics"][0]
        item["issue"] = None
        self.assertIn("needs an owning issue or a reason", self.problems())
        item["reason"] = "No open issue covers this."
        self.assertEqual(self.problems(), "")
        item["kind"] = "unknown"
        self.assertIn("diagnostic has no kind", self.problems())

    def test_trigger_must_report_its_diagnostic(self):
        trigger = self.document["diagnostics"][0]["trigger"]
        trigger["combination"] = "ty=Native, state=cell Native"
        self.assertIn("trigger does not report the diagnostic", self.problems())

    def test_edited_proof_label(self):
        self.outcome(claims=[])["proof"]["reverse"] = "proved"
        self.assertIn("not in generated form", self.problems())

    def test_emit_keeps_owners_and_reports_a_new_diagnostic(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            script = root / "scripts" / SCRIPT.name
            script.parent.mkdir()
            script.write_text(SCRIPT.read_text())
            inventory = root / checker.INVENTORY.relative_to(ROOT)
            inventory.parent.mkdir(parents=True)
            inventory.write_text(checker.render(self.document))
            derived = root / "derived.jsonl"
            self.rows.append(probe("OpaqueString", "no strings"))
            derived.write_text(
                "\n".join(json.dumps(line) for line in [{"claims": CLAIMS}, *self.rows])
            )
            result = subprocess.run(
                [sys.executable, str(script), "--emit", "--derived", str(derived)],
                capture_output=True,
                text=True,
                check=False,
            )
            emitted = json.loads(inventory.read_text())
        self.assertEqual(result.returncode, 1)
        self.assertIn("diagnostic has no kind: no strings", result.stderr)
        self.assertNotIn("no casts", result.stderr)
        self.assertEqual(emitted["diagnostics"][0]["issue"], 97)

    def test_committed_inventory_is_consistent(self):
        text = checker.INVENTORY.read_text()
        document = json.loads(text)
        problems, _ = checker.check_document(document)
        self.assertEqual(problems, [])
        rows = list(checker.expand(document))
        self.assertEqual(
            checker.summarize({c["id"]: c for c in document["claims"]}, rows), document["summary"]
        )
        self.assertEqual(checker.render(document), text)


if __name__ == "__main__":
    unittest.main()
