from concurrent.futures import ThreadPoolExecutor
import unittest

from test_guide_examples import NOCTIUM, REFUSED, check, linked_repository, shell


CONTRACT = """import Noctium
open scoped Noctium

noctium_circuit payment where
  public amount : UInt 16
  public fee : UInt 16
  public flag : Bool
  private cap : UInt 16
end

noctium_contract Till where
  cell left : UInt 16
  cell sum : UInt 32
  cell share : UInt 16
  map owed : UInt 8 => UInt 16
  constructor() where
    initialize left := 20
    initialize sum := 25
    initialize share := 5
  end
  noctium_function take(value : UInt 16) : Unit where
    read left as a
    assert value <= a, "function"
    write left := a - value
  end
  entry one uses payment where
    read left as a
    read sum as s
    assert amount <= a, "one"
    write left := a - amount
    write sum := s - amount
  end
  entry two uses payment where
    read left as a
    read share as b
    assert amount <= a, "first"
    assert amount <= b, "second"
    write left := a - amount
    write share := b - amount
  end
  entry half uses payment where
    read left as a
    read share as b
    assert amount <= a, "amount"
    write left := a - amount
    write share := b - fee
  end
  entry late uses payment where
    read left as a
    write left := a - amount
    assert amount <= a, "late"
  end
  entry guarded uses payment where
    read left as a
    when flag assert amount <= a, "guarded"
    write left := a - amount
  end
  entry branch uses payment where
    read left as a
    if flag then { assert amount <= a, "branch" } else { }
    write left := a - amount
  end
  entry casts uses payment where
    read left as a
    read sum as s
    assert cast(UInt 32, amount) <= cast(UInt 64, a), "casts"
    write left := cast(UInt 16, a - amount)
    write sum := s - cast(UInt 32, amount)
  end
  entry again uses payment where
    read left as a
    read share as b
    assert b <= a, "again"
    write share := amount
    read share as c
    write left := a - c
  end
  entry chain uses payment where
    read left as a
    assert amount <= a, "chain amount"
    let rest := a - amount
    assert fee <= rest, "chain fee"
    write left := rest - fee
  end
  entry both uses payment where
    read left as a
    read share as b
    assert andThen(amount <= a, fee <= b), "both"
    write left := a - amount
    write share := b - fee
  end
  entry strict uses payment where
    read left as a
    assert a > amount, "strict"
    write left := a - amount
  end
  entry literal uses payment where
    read left as a
    read share as b
    assert 5 <= b, "literal"
    write share := b - 5
    write left := a - amount
  end
  entry named uses payment where
    read left as a
    let enough := amount <= a
    assert enough, "named"
    let rest := select(flag, a - amount, a)
    write left := rest
  end
  entry shown uses payment where
    read left as a
    assert amount <= cap, "shown"
    write left := disclose(a - amount)
  end
  entry kept uses payment where
    read left as a
    assert amount <= cap, "kept"
    write left := a - amount
  end
  entry called uses payment where
    take(amount)
  end
  entry twice uses payment where
    read share as b
    for i in 0 ..< 2 do
      read left as a
      assert amount <= a, "twice"
      write left := a - amount
    end
  end
  entry result uses payment where
    read left as a
    assert amount <= a, "result"
    return rest : UInt 16 := a - amount
  end
  entry wider uses payment where
    read left as a
    let part := cast(UInt 32, amount)
    assert part <= a, "wider"
    write left := cast(UInt 16, a - part)
  end
  entry rebound uses payment where
    read left as a
    read sum as s
    assert fee <= a, "rebound"
    write left := a - fee
    write sum := s - fee
    read left as b
    assert amount <= b, "after"
    write left := b - amount
  end
  entry shadowed uses payment where
    read share as b
    read left as a
    assert amount <= b, "shadowed"
    write left := let amount := fee in a - amount
  end
  entry same uses payment where
    read left as a
    assert amount <= a, "same"
    when amount <= a write left := a - amount
  end
end
"""

TESTS = """import Contract
import Noctium.Testing
open Noctium.Testing
test_interface Till

private def books (s : Snapshot Till) (left sum share : Nat) : Check Unit := do
  unless Till.left s == some left do throw "left"
  unless Till.sum s == some sum do throw "sum"
  unless Till.share s == some share do throw "share"

def tests : List Test := [
  unit "covers" do
    let s ← Till.deploy
%s
]
"""

COVERED = [
    ("one", (20, 0), ("0", "5", "5"), [("one", 21, 0, 0)]),
    ("two", (5, 0), ("15", "25", "0"), [("second", 6, 0, 0), ("first", 21, 0, 0)]),
    ("half", (20, 5), ("0", "25", "0"), [("amount", 21, 5, 0)]),
    ("casts", (20, 0), ("0", "5", "5"), [("casts", 21, 0, 0)]),
    ("again", (20, 0), ("0", "25", "20"), []),
    ("chain", (13, 7), ("0", "25", "5"),
     [("chain amount", 21, 0, 0), ("chain amount", 21, 25, 0), ("chain fee", 13, 8, 0)]),
    ("both", (20, 5), ("0", "25", "0"), [("both", 21, 5, 0), ("both", 20, 6, 0), ("both", 21, 6, 0)]),
    ("strict", (19, 0), ("1", "25", "5"), [("strict", 20, 0, 0), ("strict", 21, 0, 0)]),
    ("literal", (0, 0), ("20", "25", "0"), []),
    ("named", (20, 0), ("0", "25", "5"), [("named", 21, 0, 30)]),
    ("shown", (20, 0), ("0", "25", "5"), [("shown", 21, 0, 10), ("shown", 6, 0, 5)]),
    ("kept", (20, 0), ("0", "25", "5"), [("kept", 6, 0, 5)]),
    ("called", (20, 0), ("0", "25", "5"), [("function", 21, 0, 0)]),
    ("twice", (10, 0), ("0", "25", "5"), [("twice", 11, 0, 0), ("twice", 21, 0, 0)]),
    ("result", (20, 0), ("20", "25", "5"), [("result", 21, 0, 0)]),
    ("wider", (20, 0), ("0", "25", "5"), [("wider", 21, 0, 0)]),
    ("rebound", (13, 7), ("0", "18", "5"), [("rebound", 0, 21, 0), ("after", 14, 7, 0)]),
    ("shadowed", (5, 6), ("14", "25", "5"), [("shadowed", 6, 0, 0)]),
    ("same", (20, 0), ("0", "25", "5"), [("same", 21, 0, 0)]),
]


def call(entry, amount, fee, cap):
    return f"(Till.{entry} (amount := {amount}) (fee := {fee}) (flag := true) (cap := {cap}))"


def run(lines):
    with linked_repository("covers-") as work:
        (work / "Contract.lean").write_text(CONTRACT)
        (work / "Tests.lean").write_text(TESTS % "\n".join("    " + line for line in lines))
        result = shell("noctium test", work)
        return result, result.stdout + result.stderr


class AssertCovers(unittest.TestCase):
    maxDiff = None

    @classmethod
    def setUpClass(cls):
        if not NOCTIUM.is_file():
            raise RuntimeError("build the compiler with `lake build` first")

    def test_the_circuit_refuses_by_the_assert_and_the_state_stays(self):
        lines = []
        for entry, (amount, fee), state, refusals in COVERED:
            for text, amount_refused, fee_refused, cap in refusals:
                action = call(entry, amount_refused, fee_refused, cap)
                lines += [f'let r ← refuse s "{text}" {action}', "books r 20 25 5"]
            lines += [f"let r ← call s {call(entry, amount, fee, 65535)}", f"books r {' '.join(state)}"]
        result, output = run(lines)
        self.assertEqual(result.returncode, 0, output)
        for entry, _, _, refusals in COVERED:
            with self.subTest(entry=entry):
                count = f"{len(refusals)} refused by the circuit" if refusals else "0 refused"
                self.assertIn(f"Till.{entry} compiled replay: 1 accepted, {count}", output)

    def test_an_uncovered_subtraction_stops_before_the_circuit(self):
        cases = [
            ("half", None, 20, 6, 0, "'assert b <= a'"),
            ("half", "amount", 21, 6, 0, "`assert fee <= b`"),
            ("late", "late", 21, 0, 0, "'assert b <= a'"),
            ("guarded", "guarded", 21, 0, 0, "`assert amount <= a`"),
            ("branch", "branch", 21, 0, 0, "`assert amount <= a`"),
            ("again", None, 21, 0, 0, "'assert b <= a'"),
            ("literal", None, 21, 0, 0, "'assert b <= a'"),
            ("kept", "kept", 21, 0, 10, "`assert amount <= a`"),
        ]

        def attempt(case):
            entry, text, amount, fee, cap, _ = case
            verb = f'refuse s "{text or "subtraction"}"'
            return run([f"discard ({verb} {call(entry, amount, fee, cap)})"])

        with ThreadPoolExecutor(4) as pool:
            attempts = list(pool.map(attempt, cases))
        for (entry, *_, advice), (result, output) in zip(cases, attempts):
            with self.subTest(entry=entry):
                self.assertTrue(REFUSED(result), output)
                self.assertNotIn("PASS compiled circuit replay", output)
                self.assertIn("subtraction", output.lower())
                self.assertIn(advice, output)

    def test_a_private_condition_is_accepted_as_before(self):
        status, output = check(CONTRACT)
        self.assertEqual(status, 0, output)


if __name__ == "__main__":
    unittest.main()
