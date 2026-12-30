import importlib.util
import itertools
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
RECORD = json.loads(ev.CASES.read_text())
HASHES = RECORD["fixtureSha256"]
CASES = {(c["operation"], c["case"]): c for c in RECORD["casesExpectedBeforeRun"]}


class WholeCalls(unittest.TestCase):
    def check_case(self, operation, name):
        case = CASES[(operation, name)]
        result = ev.assess(case, HASHES)
        if isinstance(case["expected"], list):
            self.assertTrue(result["accepted"], result)
            self.assertEqual(result["stateAfter"], case["expected"])
            self.assertEqual(result["outputs"], case.get("answer", result["outputs"]))
        else:
            self.assertFalse(result["accepted"], result)
            self.assertEqual([result["stage"], result["step"], result["reason"]],
                             RECORD["refusedAt"][operation][name])
        self.assertIn(result.get("planMatches"), (True, None))
        if operation != "EitherKey.stop" and result.get("stage") != "circuit":
            self.assertIs(result["planMatches"], True)
        return result

    def test_case_table(self):
        self.assertEqual(len(CASES), len(RECORD["casesExpectedBeforeRun"]))
        self.assertEqual({(operation, name) for operation, cases in RECORD["refusedAt"].items()
                          for name in cases},
                         {key for key, case in CASES.items() if isinstance(case["expected"], str)})
        self.assertEqual({f"{operation}.{kind}" for operation, _ in CASES
                          for kind in ("zkir", "impact.json") if operation != "EitherKey.stop"},
                         set(HASHES))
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

    def test_every_other_plan_step_is_a_difference(self):
        for key in (("Mine.transfer", "known"), ("TwoCodeRelease.approve", "nothing approved, A"),
                    ("Token.debit", "normal"), ("Counter.increment", "normal")):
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


class EmergencyStop(unittest.TestCase):
    OPERATION = "EitherKey.stop"

    def run_with(self, name, changes):
        case = CASES[(self.OPERATION, name)]
        circuit, _ = ev.load_operation(self.OPERATION, HASHES)
        public = [changes.get(place, value) for place, value in enumerate(case["public"])]
        impacts, _ = ev.circuit_run(circuit, public, case["private"])
        return ev.ledger_run(impacts, ev.state_from(None, case["stateBefore"]))

    def test_the_circuit_is_the_one_of_the_accepted_claim(self):
        claim = (ev.ROOT / "examples/EitherKey/CLAIM.md").read_text()
        self.assertIn(f"SHA-256 {RECORD['stopCircuitSha256']}, for Ledger", claim)

    def test_both_codes_publish_the_same(self):
        first, second = (ev.assess(CASES[(self.OPERATION, name)], HASHES) for name in ("A", "B"))
        self.assertTrue(first["accepted"])
        self.assertEqual(first, second)

    def test_half_a_fingerprint_is_not_enough(self):
        for name in ("A", "B"):
            public = CASES[(self.OPERATION, name)]["public"]
            for limb in range(4):
                own = limb // 2 == (name == "B")
                words = "circuit 151: assertion failed" if own else "ledger .*: ledger read mismatch"
                with self.subTest(name=name, limb=limb), self.assertRaisesRegex(ev.Refusal, words):
                    self.run_with(name, {limb: public[limb] ^ 1})

    def test_a_public_value_out_of_range_is_refused(self):
        for place, value, row in ((0, 1 << 8, 66), (1, 1 << 248, 68), (2, 1 << 8, 70),
                                  (3, 1 << 248, 72), (4, 2, 74)):
            with self.subTest(place=place), self.assertRaisesRegex(ev.Refusal, f"circuit {row}:"):
                self.run_with("A", {place: value})


class ReleaseWithTwoCodes(unittest.TestCase):
    """Chosen calls are no proof. The proof and its limits are in examples/TwoPersonBlind/CLAIM.md."""

    OPERATION = "TwoCodeRelease.approve"
    STATES = {(0, 0): "nothing approved", (1, 0): "A approved", (0, 1): "B approved", (1, 1): "both approved"}

    def flags_after(self, flags, code):
        result = ev.assess(CASES[(self.OPERATION, f"{self.STATES[flags]}, {code}")], HASHES)
        return tuple(result["stateAfter"][2:]) if result["accepted"] else flags

    def test_no_order_of_up_to_six_calls_releases_with_one_code(self):
        after = {(flags, code): self.flags_after(flags, code)
                 for flags in self.STATES for code in ("A", "B", "wrong")}
        orders = released = 0
        for length in range(7):
            for order in itertools.product(("A", "B", "wrong"), repeat=length):
                flags = (0, 0)
                for code in order:
                    flags = after[flags, code]
                self.assertEqual(flags == (1, 1), {"A", "B"} <= set(order), order)
                orders, released = orders + 1, released + (flags == (1, 1))
        self.assertEqual((orders, released), (1093, 846))

    def test_only_the_two_written_flags_show_which_code_was_used(self):
        first, second = (ev.assess(CASES[(self.OPERATION, f"nothing approved, {code}")], HASHES)["impacts"]
                         for code in ("A", "B"))
        self.assertEqual([(a["row"], a["words"][-1], b["words"][-1])
                          for a, b in zip(first, second, strict=True) if a != b],
                         [(182, 1, 0), (189, 0, 1)])

    def test_the_constructor_of_the_plan_refuses_equal_fingerprints(self):
        _, plan = ev.load_operation(self.OPERATION, HASHES)
        [action] = plan["constructor"]["actions"]
        self.assertEqual(action["effect"]["op"], "require")
        for prints, allowed in (((5, 6), 1), ((5, 5), 0), ((5, 5 + (1 << 248)), 1)):
            context = dict(zip(("codeHashA", "codeHashB"), prints))
            with self.subTest(prints=prints):
                self.assertEqual(ev.expr(action["effect"]["condition"], context), allowed)


if __name__ == "__main__":
    unittest.main()
