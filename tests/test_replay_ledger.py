import json
import shutil
import sys
import unittest
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
import random_contracts as random

SOURCE = """noctium_circuit Once where
  public amount : UInt 8
  assert amount == 1, "one"
end

noctium_circuit Amount where
  public amount : UInt 8
end

noctium_circuit Secret where
  public amount : UInt 8
  private secret : UInt 8
  assert secret == amount, "secret"
end

noctium_contract Subject where
  counter total
  counter balance
  cell last : UInt 8
  tree nested : UInt 8 => UInt 8 => UInt 8
  entry checked uses Once where
    increment balance by 1
  end
  entry subtracted uses Amount where
    write last := amount - 1
    increment balance by 1
  end
  entry erased uses Amount where
    remove nested[amount][0]
  end
  entry seen uses Secret where
    read total as before
    assert before == 0, "before"
    increment balance by 1
    read total as after
    assert after == 3, "after"
  end
end
"""
FULL = str(2**64 - 1)


def call(operation, amount, **more):
    before = {"total": "0", "balance": FULL, "last": "0", "nested": []}
    expected = {"outputs": {}, "refused": True, "state": {}}
    return {
        "operation": operation,
        "before": before,
        "expected": expected,
        "inputs": {"amount": str(amount), **more},
    }


def replaced(value, change):
    """Return the JSON value with every part changed for which the change gives a new part."""
    new = change(value)
    if new is not None:
        return new
    if isinstance(value, dict):
        return {key: replaced(item, change) for key, item in value.items()}
    return [replaced(item, change) for item in value] if isinstance(value, list) else value


def literal(tag, old, new):
    """Replace a number on the right of one kind of expression."""

    def change(part):
        if isinstance(part, dict) and part.get("tag") == tag and part["right"].get("value") == old:
            maximum = str(max(int(part["right"]["maximum"]), int(new)))
            return {**part, "right": {**part["right"], "value": new, "maximum": maximum}}
        return None

    return change


def narrowed(part):
    """Narrow the first key of a removal to four bits."""
    if isinstance(part, dict) and part.get("op") == "mapRemove":
        first, *rest = part["keys"]
        key = first["expression"]
        small = {"tag": "cast", "type": "UIntRange<16>", "value": key["value"]}
        return {**part, "keys": [{**first, "expression": {**key, "value": small}}, *rest]}
    return None


class LedgerRefusals(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        env = random.build()
        scratch = TemporaryDirectory(dir=random.WORK)
        cls.addClassCleanup(scratch.cleanup)
        calls = [
            call("checked", 1),
            call("subtracted", 1),
            call("erased", 16),
            call("seen", 7, secret="7"),
        ]
        job = {"name": "ledger", "source": SOURCE, "calls": calls}
        [result] = random.compile_jobs(env, [job], Path(scratch.name) / "part")
        if result["stage"] != "judge":
            raise AssertionError(result)
        cls.folder = Path(scratch.name) / "part/ledger"
        refused = json.loads((cls.folder / "refused.json").read_text())
        cls.rows = {row["operation"]: row for row in refused}

    def replay(self, operation, kind=None, change=None, named=False, **row):
        """Replay one recorded call after a change of the plan or the circuit.

        The generator lists no circuits. With named, they are there as from noctium compile.
        """
        with TemporaryDirectory(dir=random.WORK) as scratch:
            artifacts = Path(scratch) / "artifacts"
            shutil.copytree(self.folder / "artifacts", artifacts)
            record = json.loads((artifacts / "noctium.json").read_text())
            [contract] = record["contracts"]
            entry = next(item for item in contract["entrypoints"] if item["name"] == operation)
            if kind:
                path = artifacts / entry[f"native{kind}File"]
                before = json.loads(path.read_text())
                after = replaced(before, change)
                self.assertNotEqual(after, before)
                path.write_text(json.dumps(after))
                entry[f"native{kind}Sha256"] = sha256(path.read_bytes()).hexdigest()
            if named:
                checks = entry["assertionDiagnostics"][:1]
                record["circuits"] = [{"name": entry["circuit"], "assertionDiagnostics": checks}]
            (artifacts / "noctium.json").write_text(json.dumps(record))
            return random.replay(artifacts, [self.rows[operation] | row])

    def assert_refused(self, operation, kind, change, *texts, named=False):
        for any_constraint in (False, True):
            with self.subTest(operation=operation, any_constraint=any_constraint):
                row = {"anyConstraint": any_constraint, "named": named}
                self.assertEqual(self.replay(operation, **row)["complaints"], [])
                complaints = self.replay(operation, kind, change, **row)["complaints"]
                self.assertEqual(len(complaints), 1, "the replay goes on")
                for text in texts:
                    self.assertIn(text, complaints[0])

    def test_the_recorded_calls_are_refused_by_the_ledger(self):
        for operation in ("checked", "subtracted", "erased", "seen"):
            with self.subTest(operation=operation):
                answer = self.replay(operation)
                self.assertEqual((answer["complaints"], answer["ledger"]), ([], 1))

    def test_an_assertion_before_the_step_must_pass(self):
        early = "before the recorded ledger refusal: an assertion does not hold"
        for operation, change, place in (
            ("checked", literal("eq", "1", "2"), " at Subject.lean:3:3: one"),
            ("seen", literal("eq", "0", "1"), ": before"),
        ):
            self.assert_refused(operation, "Plan", change, early)
            self.assert_refused(operation, "Plan", change, early, place, named=True)

    def test_a_subtraction_before_the_step_must_not_underflow(self):
        self.assert_refused(
            "subtracted",
            "Plan",
            literal("usub", "1", "2"),
            "before the recorded ledger refusal",
            "unsigned subtraction underflow",
        )

    def test_the_key_of_the_recorded_step_must_fit(self):
        self.assert_refused(
            "erased", "Plan", narrowed, "before the recorded ledger refusal", "[CastRange]"
        )

    def test_an_assertion_after_the_step_is_not_asked(self):
        self.assertEqual(self.rows["seen"]["ledgerRefusal"]["laterAssertions"], 1)
        refusal = self.rows["seen"]["ledgerRefusal"]
        for later, text in (
            (0, ": after"),
            (
                9,
                "before the recorded ledger refusal: the plan has 3 assertions, the record names 9",
            ),
        ):
            with self.subTest(later=later):
                answer = self.replay(
                    "seen", named=True, ledgerRefusal=refusal | {"laterAssertions": later}
                )
                self.assertIn(text, answer["complaints"][0])

    def test_a_circuit_that_reads_more_than_the_call_has_is_refused(self):
        for op, text in (
            ("public_input", "more ledger values"),
            ("private_input", "more private values"),
        ):
            row = {"op": op, "type": "Scalar<BLS12-381>", "guard": None, "output": "%extra"}

            def added(part, row=row):
                if isinstance(part, dict) and "instructions" in part:
                    return {**part, "instructions": [row, *part["instructions"]]}
                return None

            for operation in ("checked", "seen"):
                self.assert_refused(operation, "Circuit", added, text)

    def test_a_ledger_refusal_does_not_count_as_a_call_of_the_circuit(self):
        artifacts = self.folder / "artifacts"
        run = random.subprocess.run(
            [random.JUDGE, "replay", artifacts],
            input=json.dumps([self.rows["checked"]]),
            capture_output=True,
            text=True,
            check=False,
        )
        self.assertEqual(run.returncode, 0, run.stdout)
        self.assertIn("PASS compiled circuit replay (0 calls)", run.stdout)
        self.assertIn("1 calls refused before the circuit by ledger rules.", run.stdout)
        self.assertIn("no accepted call, circuit not checked for these refusals", run.stdout)


if __name__ == "__main__":
    unittest.main()
