import importlib.util
import json
import sys
import unittest
from pathlib import Path
from unittest import mock

EVERY_PULL_REQUEST = True
MODULE = Path(__file__).resolve().parents[1] / "scripts/proofs/evaluate_circuits.py"
SPEC = importlib.util.spec_from_file_location("evaluate_circuits", MODULE)
ev = importlib.util.module_from_spec(SPEC)
sys.modules[SPEC.name] = ev
SPEC.loader.exec_module(ev)
RECORD = json.loads(ev.RECORD.read_text())
HASHES = RECORD["fixtureSha256"]
CASES = {(c["operation"], c["case"]): c for c in RECORD["casesExpectedBeforeRun"]}


class WholeCalls(unittest.TestCase):
    def check_case(self, operation, name):
        case = CASES[(operation, name)]
        result = ev.assess(case, HASHES)
        expected = case["expected"]
        if isinstance(expected, list):
            self.assertTrue(result["accepted"], result)
            self.assertEqual(result["stateAfter"], expected)
            if operation != "EitherKey.stop":
                self.assertIs(result["planMatches"], True)
        else:
            self.assertFalse(result["accepted"], result)
            if expected == "refused: ledger read mismatch":
                self.assertEqual(result["stage"], "ledger")
                self.assertEqual(result["reason"], "ledger read mismatch")
                self.assertIs(result["planMatches"], True)
        return result

    def test_source_refusal_rows(self):
        expected = {
            ("CheckIn.arrive", "zero"): 7,
            ("CheckIn.arrive", "already checked"): 10,
            ("SharedPrice.reprice", "stale"): 8,
            ("OpenZeppelinPort.PublicSupply.addSupply", "largest plus one"): 13,
            ("OpenZeppelinPort.PublicSupply.subSupply", "one more"): 11,
            ("Token.debit", "one more"): 14,
            ("Token.debit", "unknown"): 11,
            ("Mine.mint", "wrong owner"): 149,
            ("Mine.mint", "overflow"): 156,
            ("Mine.transfer", "overdraw"): 157,
            ("Mine.transfer", "same"): 154,
            ("Mine.transfer", "wrong spender"): 149,
            ("EitherKey.stop", "wrong"): 151,
            ("EitherKey.stop", "stopped"): 76,
        }
        for (operation, name), row in expected.items():
            with self.subTest(operation=operation, case=name):
                result = self.check_case(operation, name)
                self.assertEqual((result["stage"], result["step"]), ("circuit", row))

    def test_case_table(self):
        self.assertEqual(len(CASES), len(RECORD["casesExpectedBeforeRun"]))
        self.assertEqual(len({k[0] for k in CASES}), 9)
        self.assertEqual(len(HASHES), 16)
        for operation, name in CASES:
            with self.subTest(operation=operation, name=name):
                self.check_case(operation, name)

    def test_strict_less_than(self):
        self.check_case("CheckIn.arrive", "positive")
        self.check_case("Token.debit", "everything spent")

    def test_subtraction_range(self):
        case = CASES[("OpenZeppelinPort.PublicSupply.subSupply", "one more")]
        circuit, _ = ev.load_operation(case["operation"], HASHES)
        with self.assertRaisesRegex(ev.Refusal, "circuit 11: range check failed"):
            ev.circuit_run(circuit, case["public"], case["private"])

    def test_guarded_step(self):
        case = CASES[("Mine.transfer", "new")]
        result = ev.assess(case, HASHES)
        self.assertTrue(result["accepted"])
        self.assertEqual([x["row"] for x in result["impacts"] if not x["active"]], [173,174,175])
        self.assertTrue(result["planMatches"])

    def test_guarded_input(self):
        case = CASES[("Mine.mint", "new")]
        self.assertTrue(ev.assess(case, HASHES)["accepted"])

    def test_key_sensitive_map(self):
        self.check_case("Token.debit", "normal")
        self.check_case("Mine.transfer", "known")

    def test_digest(self):
        name = "CheckIn.arrive.zkir"
        raw = (ev.FIXTURES/name).read_bytes()
        with self.assertRaisesRegex(ev.Refusal, "digest mismatch"):
            ev.verify_bytes(raw[:-1] + b" ", HASHES[name])

    def test_unknown_operation(self):
        circuit, _ = ev.load_operation("Counter.increment", HASHES)
        circuit["instructions"][0]["op"] = "unknown"
        with self.assertRaisesRegex(ev.Refusal, "unknown operation"):
            ev.circuit_run(circuit, [], [])

    def test_missing_input(self):
        circuit, _ = ev.load_operation("CheckIn.arrive", HASHES)
        with self.assertRaisesRegex(ev.Refusal, "missing public_input"):
            ev.circuit_run(circuit, [1], [])

    def test_unused_input(self):
        circuit, _ = ev.load_operation("Counter.increment", HASHES)
        with self.assertRaisesRegex(ev.Refusal, "unused private_input"):
            ev.circuit_run(circuit, [], [1])

    def test_invalid_ledger_word(self):
        with self.assertRaisesRegex(ev.Refusal, "word is no supported ledger step"):
            ev.ledger_run([{"active": True, "words": [0x77]}], (ev.Cell(8, 1),))

    def test_map_key_type(self):
        state = (ev.Map(ev.P-2, {ev.Cell(ev.P-2, 7): ev.Cell(4, 5)}),)
        rows = [{"active": True, "words": [0x51, 1, 1, 0, 1, 1, 7]}]
        with self.assertRaisesRegex(ev.Refusal, "map key type mismatch"):
            ev.ledger_run(rows, state)

    def test_dishonest_read(self):
        self.check_case("Token.debit", "dishonest read")
        self.check_case("SharedPrice.reprice", "dishonest read")

    def test_the_record_holds_the_results_of_this_run(self):
        found = json.loads(json.dumps(ev.report()))
        recorded = json.loads(json.dumps(RECORD["results"]))
        for row in recorded:
            if row["operation"] == "EitherKey.stop" and row["found"]["accepted"]:
                self.assertIs(row["found"]["planMatches"], True)
                row["found"]["planMatches"] = None
        self.assertEqual(recorded, found)
        results = [row["found"] for row in RECORD["results"]]
        compared = [row["planMatches"] for row in results if row.get("planMatches") is not None]
        accepted = sum(row["accepted"] for row in results)
        self.assertEqual(
            {key: value for key, value in RECORD["comparison"].items() if type(value) is int},
            {"cases": len(results), "accepted": accepted, "refused": len(results) - accepted,
             "planComparisons": len(compared), "planMatches": sum(compared)})

    def test_every_other_plan_step_is_a_difference(self):
        for key in (("Mine.transfer", "known"), ("Token.debit", "normal"), ("Counter.increment", "normal")):
            circuit, plan = ev.load_operation(key[0], HASHES)
            for index, step in enumerate(plan["operations"]):
                other = {"op": "dup" if step["op"] == "member" else "member"}
                for kind, steps in (("removed", []), ("doubled", [step, step]), ("replaced", [other])):
                    changed = {**plan, "operations": [
                        *plan["operations"][:index], *steps, *plan["operations"][index + 1:]]}
                    with (self.subTest(key=key, index=index, kind=kind),
                          mock.patch.object(ev, "load_operation", lambda *_: (circuit, changed))):
                        self.assertIs(ev.assess(CASES[key], HASHES)["planMatches"], False)

    def test_the_ledger_refuses_a_weak_or_unfinished_state_and_another_width(self):
        state = (ev.Cell(8, 1),)

        def run(*rows):
            return ev.ledger_run([{"active": True, "words": words} for words in rows], state)

        slot = [0x10, 1, 1, 1, 0]
        self.assertEqual(run(slot, [0x11, 1, 1, 8, 5], [0x91]), (ev.Cell(8, 5),))
        self.assertEqual(run([0x30], [0x50, 1, 1, 0], [0x0c, 1, 8, 1]), state)
        for words, rows in (
            ("weak state returned", (slot, [0x10, 1, 1, 8, 5], [0x91])),
            ("final stack length mismatch", ([0x30],)),
            ("ledger read mismatch", ([0x30], [0x50, 1, 1, 0], [0x0c, 1, 4, 1])),
        ):
            with self.subTest(words=words), self.assertRaisesRegex(ev.Refusal, words):
                run(*rows)


if __name__ == "__main__":
    unittest.main()
