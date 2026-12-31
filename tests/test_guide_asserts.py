import json
import re
import subprocess
import tempfile
import unittest
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

from test_guide_examples import NOCTIUM, REFUSED, ROOT, check, linked_repository, noctium, shell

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
  entry narrow uses payment where
    read left as a
    assert add(a, amount) <= 65535, "narrow"
    write left := cast(UInt 16, add(a, amount))
  end
  entry less uses payment where
    read left as a
    assert amount < a, "less"
    let rest := a - amount
    write left := rest - 1
  end
  entry capped uses payment where
    read left as a
    let p := disclose(cap)
    assert p <= a, "capped"
    write left := a - p
  end
  entry apart uses payment where
    assert amount <= 10, "amount"
    assert cap <= 10, "cap"
    write left := amount
  end
end
"""

SHELF = """import Noctium
open scoped Noctium

noctium_circuit request where
  public key : UInt 8
  public amount : UInt 16
end

noctium_contract Shelf where
  map single : UInt 8 => UInt 16
  tree pairs : UInt 8 => struct Pair {
    held : UInt 16
    ready : Bool
  }
  tree nested : UInt 8 => UInt 8 => UInt 16
  tree counts : UInt 8 => Counter
  tree lists : UInt 8 => List UInt 16
  list queue : UInt 16
  counter total
  cell root : Native
  entry fill uses request where
    insert single[key] := amount
    insert pairs[key] := fields(amount, true)
    insert nested[key] := emptyMap
    insert nested[key][key] := amount
    insertDefault counts[key]
    insertDefault lists[key]
  end
  entry table uses request where
    insert nested[key] := emptyMap
  end
  entry owes uses request where
    member single[key] as known
    assert known, "unknown account"
    read single[key] as held
    assert amount <= held, "too much"
    insert single[key] := held - amount
  end
  entry keyed uses request where
    read single[key] as held
    assert amount <= held, "no key"
    read single[cast(UInt 8, held - amount)] as other
    insert single[key] := other
  end
  entry pair uses request where
    member pairs[key] as known
    assert known, "no pair"
    read pairs[key] as p
    insert pairs[key] := fields(p_held - amount, p_ready)
  end
  entry inner uses request where
    member nested[key] as outer
    assert outer, "no outer"
    member nested[key][key] as known
    assert known, "no inner"
    read nested[key][key] as held
    insert nested[key][key] := held - amount
  end
  entry sized uses request where
    member nested[key] as outer
    assert outer, "no table"
    size nested[key] as n
    assert n < 2, "full"
  end
  entry count uses request where
    member counts[key] as known
    assert known, "no counter"
    increment counts[key] by 1
    read counts[key] as c
  end
  entry push uses request where
    member lists[key] as known
    assert known, "no list"
    length lists[key] as n
    pushFront lists[key] := amount
  end
  entry front uses request where
    assert amount == 0, "front"
    head queue as first
  end
  entry lower uses request where
    assert amount == 0, "lower"
    decrement total by 1
  end
  entry invert uses request where
    assert amount == 0, "invert"
    write root := inv(cast(Native, key - 7))
  end
  entry again uses request where
    assert amount == 0, "again"
    assert missing(single[key]), "taken"
    insert single[key] := amount
  end
end
"""

BOUNDS = """import Noctium
open scoped Noctium

noctium_circuit request where
  public amount : UInt 16
  public value : Native
  public flag : Bool
  public fee : UInt 16
end

noctium_circuit scaled where
  public amount : UInt 16
  public value : Native
  public flag : Bool
  public fee : UInt 16
  assert amount <= 9, "scaled"
  output part : UIntRange 10 := disclose(cast(UIntRange 10, amount))
end

noctium_contract Bounds where
  cell small : UIntRange 10
  cell left : UInt 16
  cell share : UInt 16
  cell root : Native
  constructor() where
    initialize left := 20
  end
  noctium_function store(n : UInt 16) : Unit where
    assert n <= 9, "called"
    write small := cast(UIntRange 10, n)
  end
  entry narrow uses request where
    assert amount <= 9, "narrow"
    write small := cast(UIntRange 10, amount)
  end
  entry called uses request where
    store(amount)
    store(amount)
  end
  entry loop uses request where
    for i in 0 ..< 2 do
      assert amount <= 9, "loop"
      write small := cast(UIntRange 10, amount)
    end
  end
  entry branch uses request where
    if flag then {
      assert amount <= 9, "branch"
      write small := cast(UIntRange 10, amount)
    } else { }
  end
  entry guarded uses request where
    assert amount <= 9, "guarded"
    when flag write small := cast(UIntRange 10, amount)
  end
  entry minus uses request where
    read left as a
    assert a - amount <= 9, "minus"
    write small := cast(UIntRange 10, a - amount)
  end
  entry total uses request where
    assert add(amount, 1) <= 9, "total"
    write small := cast(UIntRange 10, add(amount, 1))
  end
  entry product uses request where
    assert mul(amount, 2) <= 9, "product"
    write small := cast(UIntRange 10, mul(amount, 2))
  end
  entry mixed uses request where
    assert amount <= 9, "mixed"
    write left := assert(amount != 3, "inside", amount)
    write small := cast(UIntRange 10, amount)
  end
  entry inverse uses request where
    assert value != 0, "inverse"
    when flag write root := inv(value)
  end
  entry limit uses request where
    read left as a
    assert amount <= a, "limit"
    when a - amount > 5 read share as b
  end
  entry limitSum uses request where
    read left as a
    assert amount <= a, "limitSum"
    when a > add(amount, 5) read share as b
  end
  entry limitWrite uses request where
    read left as a
    assert amount <= a, "limitWrite"
    when a - amount > 5 write share := amount
  end
  entry named uses request where
    assert amount <= 9, "named"
    let part := cast(UIntRange 10, amount)
    assert part > 5, "named big"
    write small := part
  end
  entry inline uses request where
    assert amount <= 9, "inline"
    assert cast(UIntRange 10, amount) > 5, "inline big"
    write left := amount
  end
  entry nonzero uses request where
    assert amount <= 9, "nonzero"
    let part := cast(UIntRange 10, amount)
    assert part != 0, "nonzero big"
    write small := part
  end
  entry scale uses scaled where
    assert part > 5, "scale big"
    write small := part
  end
  entry checked uses request where
    assert amount <= 9, "checked"
    let part := cast(UIntRange 10, amount)
    assert part > 5, "checked big"
  end
  entry other uses request where
    assert amount <= 9, "other"
    let part := cast(UIntRange 10, fee)
    assert part > 5, "other big"
    write small := part
  end
  entry stored uses request where
    assert amount <= 9, "stored"
    write small := cast(UIntRange 10, amount)
    read small as kept
    assert kept > 5, "stored big"
  end
end
"""

WALL = """import Noctium.Frontend
open scoped Noctium
noctium_witness_circuit wall where
  public flag : Bool
  public amount : UInt 8
  if flag then
    assert amount != 3, "three"
  end
@OUTPUT@end
noctium_contract Wall where
  cell small : UIntRange 10
  entry run uses wall where
    assert amount <= 9, "entry"
    write small := cast(UIntRange 10, amount)
  end
end
"""

WALL_TESTS = """import Contract
import Noctium.Testing
open Noctium.Testing
test_interface Wall
def tests : List Test := [
%s
]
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

SHELF_TESTS = """import Contract
import Noctium.Testing
open Noctium.Testing
test_interface Shelf

def tests : List Test := [
%s
]
"""

BOUNDS_TESTS = SHELF_TESTS.replace("Shelf", "Bounds")
TILL_TESTS = TESTS.split("def tests")[0] + "def tests : List Test := [\n%s\n]\n"

COVERED = [
    ("one", (20, 0), ("0", "5", "5"), [("one", 21, 0, 0)]),
    ("two", (5, 0), ("15", "25", "0"), [("second", 6, 0, 0), ("first", 21, 0, 0)]),
    ("half", (20, 5), ("0", "25", "0"), [("amount", 21, 5, 0), ("amount", 21, 6, 0)]),
    ("guarded", (20, 0), ("0", "25", "5"), [("guarded", 21, 0, 0)]),
    ("branch", (20, 0), ("0", "25", "5"), [("branch", 21, 0, 0)]),
    ("casts", (20, 0), ("0", "5", "5"), [("casts", 21, 0, 0)]),
    ("again", (20, 0), ("0", "25", "20"), []),
    ("chain", (13, 7), ("0", "25", "5"),
     [("chain amount", 21, 0, 0), ("chain amount", 21, 25, 0), ("chain fee", 13, 8, 0)]),
    ("both", (20, 5), ("0", "25", "0"), [("both", 21, 5, 0), ("both", 20, 6, 0), ("both", 21, 6, 0)]),
    ("strict", (19, 0), ("1", "25", "5"), [("strict", 20, 0, 0), ("strict", 21, 0, 0)]),
    ("literal", (0, 0), ("20", "25", "0"), []),
    ("named", (20, 0), ("0", "25", "5"), [("named", 21, 0, 30)]),
    ("shown", (20, 0), ("0", "25", "5"), [("shown", 21, 0, 10), ("shown", 6, 0, 5)]),
    ("kept", (20, 0), ("0", "25", "5"), [("kept", 6, 0, 5), ("kept", 21, 0, 10)]),
    ("called", (20, 0), ("0", "25", "5"), [("function", 21, 0, 0)]),
    ("twice", (10, 0), ("0", "25", "5"), [("twice", 11, 0, 0), ("twice", 21, 0, 0)]),
    ("result", (20, 0), ("20", "25", "5"), [("result", 21, 0, 0)]),
    ("wider", (20, 0), ("0", "25", "5"), [("wider", 21, 0, 0)]),
    ("rebound", (13, 7), ("0", "18", "5"), [("rebound", 0, 21, 0), ("after", 14, 7, 0)]),
    ("shadowed", (5, 6), ("14", "25", "5"), [("shadowed", 6, 0, 0)]),
    ("same", (20, 0), ("0", "25", "5"), [("same", 21, 0, 0)]),
    ("narrow", (65515, 0), ("65535", "25", "5"), [("narrow", 65516, 0, 0)]),
    ("less", (19, 0), ("0", "25", "5"), [("less", 20, 0, 0), ("less", 21, 0, 0)]),
]

LOST = [
    ("one", "one", 21, 0, "[DirectCheck]"),
    ("strict", "strict", 20, 0, "[CircuitAccepted]"),
    ("strict", "strict", 21, 0, "[DirectCheck]"),
    ("kept", "kept", 6, 5, "[CircuitAccepted]"),
    ("two", "second", 6, 0, "[DirectCheck]"),
    ("narrow", "narrow", 65516, 0, "[DirectCheck]"),
    ("less", "less", 20, 0, "[DirectCheck]"),
    ("capped", "capped", 0, 21, "[DirectCheck]"),
    ("two", "first", 21, 0, None),
    ("apart", "amount", 11, 10, "[CircuitAccepted]"),
    ("apart", "amount", 11, 11, None),
    ("apart", "cap", 10, 11, "[CircuitAccepted]"),
]

ABSENT = [
    ("owes", "unknown account", 0, "[CircuitAccepted]"),
    ("owes", "unknown account", 1, None),
    ("pair", "no pair", 0, "[CircuitAccepted]"),
    ("pair", "no pair", 1, "[DirectCheck]"),
    ("inner", "no outer", 0, None),
    ("inner", "no inner", 0, "[CircuitAccepted]"),
    ("sized", "no table", 0, "[CircuitAccepted]"),
    ("count", "no counter", 0, "[CircuitAccepted]"),
    ("push", "no list", 0, "[CircuitAccepted]"),
]


RANGES = [
    ("narrow", "narrow", 10, "[DirectCheck]"),
    ("narrow", "narrow", 12, "[DirectCheck]"),
    ("narrow", "narrow", 16, "[DirectCheck]"),
    ("called", "called", 12, "[DirectCheck]"),
    ("loop", "loop", 12, "[DirectCheck]"),
    ("branch", "branch", 12, "[DirectCheck]"),
    ("guarded", "guarded", 12, "[DirectCheck]"),
    ("minus", "minus", 8, "[DirectCheck]"),
    ("total", "total", 11, "[DirectCheck]"),
    ("product", "product", 6, "[DirectCheck]"),
    ("mixed", "mixed", 12, "[DirectCheck]"),
    ("named", "named", 10, "[DirectCheck]"),
    ("named", "named", 12, "[DirectCheck]"),
    ("inline", "inline", 12, "[DirectCheck]"),
    ("nonzero", "nonzero", 12, "[DirectCheck]"),
    ("scale", "scaled", 12, "[DirectCheck]"),
    ("checked", "checked", 12, "[DirectCheck]"),
    ("other", "other", 12, "[DirectCheck]"),
    ("stored", "stored", 12, "[DirectCheck]"),
]


def call(entry, amount, fee, cap):
    return f"(Till.{entry} (amount := {amount}) (fee := {fee}) (flag := true) (cap := {cap}))"


def bounds(entry, amount, flag="true"):
    return f"(Bounds.{entry} (amount := {amount}) (value := 0) (flag := {flag}) (fee := 12))"


def attempt(name, source, tests, unit):
    with linked_repository("attempt-") as work:
        (work / "Contract.lean").write_text(source)
        (work / "Tests.lean").write_text(tests % f'  unit "{name}" do\n{unit}')
        result = shell("noctium test", work)
        return result, result.stdout + result.stderr


def run(lines):
    with linked_repository("covers-") as work:
        (work / "Contract.lean").write_text(CONTRACT)
        (work / "Tests.lean").write_text(TESTS % "\n".join("    " + line for line in lines))
        result = shell("noctium test", work)
        return result, result.stdout + result.stderr


def without(source, entry, text):
    """Return the contract with one assert of one entry removed."""
    start = re.search(rf"(  entry {entry} uses|  noctium_function {entry}\(|noctium_circuit {entry} )", source).start()
    end = re.compile(r"\n(  )?end\n").search(source, start).start()
    body = source[start:end].splitlines(keepends=True)
    kept = [line for line in body if f'"{text}"' not in line]
    if len(kept) != len(body) - 1:
        raise AssertionError(f"{entry} has not one line with {text}")
    return source[:start] + "".join(kept) + source[end:]


def verdicts(source, tests, units, changed):
    """Test the source once, then replay each unit against the circuit of a changed source."""
    def judge(number):
        name = f"case {number}"
        with linked_repository("lost-") as work:
            (work / "Contract.lean").write_text(source)
            (work / "Changed.lean").write_text(changed[number])
            (work / "Tests.lean").write_text(
                tests % f'  unit "{name}" do\n{units[number]}'
                + '\n#eval Noctium.Testing.run tests "changed" "runtime/target/debug/noctium-replay"\n')
            return shell("noctium compile Changed.lean --output changed && noctium test", work)

    with ThreadPoolExecutor(4) as pool:
        return [(result.returncode, result.stdout + result.stderr)
                for result in pool.map(judge, range(len(units)))]


class AssertCovers(unittest.TestCase):
    maxDiff = None

    @classmethod
    def setUpClass(cls):
        if not NOCTIUM.is_file():
            raise RuntimeError("build the compiler with `lake build` first")

    def assert_verdicts(self, cases, results):
        for (case, expected), (status, output) in zip(cases, results, strict=True):
            with self.subTest(case=case):
                self.assertNotIn("FAIL unit", output)
                if expected is None:
                    self.assertEqual(status, 0, output)
                    self.assertEqual(output.count("PASS compiled circuit replay"), 2, output)
                else:
                    self.assertEqual(status, 1, output)
                    self.assertIn(expected, output)
                    self.assertIn(f'The source refused this call with "{case[1]}".', output)
                    self.assertEqual("not at an assertion" in output, expected == "[DirectCheck]", output)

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

    def test_a_private_amount_is_judged_by_the_circuit(self):
        result, output = run([
            f'let r ← refuse s "capped" {call("capped", 0, 0, 21)}', "books r 20 25 5",
            f'let r ← call s {call("capped", 0, 0, 20)}', "books r 0 25 5"])
        self.assertEqual(result.returncode, 0, output)
        self.assertIn("Till.capped compiled replay: 1 accepted, 1 refused by the circuit", output)

    def test_a_key_from_a_covered_subtraction(self):
        with linked_repository("keyed-") as work:
            (work / "Contract.lean").write_text(SHELF)
            (work / "Tests.lean").write_text(SHELF_TESTS % """  unit "keyed" do
    let s ← call (← Shelf.deploy) (Shelf.fill 7 9)
    discard (refuse s "no key" (Shelf.keyed 7 10))
    discard (call s (Shelf.keyed 7 2))""")
            result = shell("noctium test", work)
        output = result.stdout + result.stderr
        self.assertEqual(result.returncode, 0, output)
        self.assertIn("Shelf.keyed compiled replay: 1 accepted, 1 refused by the circuit", output)

    def test_an_unchecked_subtraction_fails_in_the_source(self):
        cases = [("half", 20, 6), ("late", 21, 0), ("again", 21, 0), ("literal", 21, 0)]

        def attempt(case):
            entry, amount, fee = case
            return run([f'discard (refuse s "subtraction" {call(entry, amount, fee, 0)})'])

        with ThreadPoolExecutor(3) as pool:
            attempts = list(pool.map(attempt, cases))
        for case, (result, output) in zip(cases, attempts):
            with self.subTest(case=case):
                self.assertTrue(REFUSED(result), output)
                self.assertNotIn("PASS compiled circuit replay", output)
                self.assertIn("'assert b <= a'", output)

    def test_a_lost_assert_is_reported(self):
        units = [f'    discard (refuse (← Till.deploy) "{text}" {call(entry, amount, 0, cap)})'
                 for entry, text, amount, cap, _ in LOST]
        results = verdicts(CONTRACT, TILL_TESTS,
                           units, [without(CONTRACT, entry, text) for entry, text, *_ in LOST])
        self.assert_verdicts([(case[:3], case[-1]) for case in LOST], results)

    def test_a_range_check_of_the_compiler_is_no_assert(self):
        units = [f'    discard (refuse (← Bounds.deploy) "{text}" {bounds(entry, amount)})'
                 for entry, text, amount, _ in RANGES]
        holders = {"called": "store", "scaled": "scaled"}
        changed = [without(BOUNDS, holders.get(text, entry), text)
                   for entry, text, *_ in RANGES]
        cases = [(case[:3], case[-1]) for case in RANGES]
        with ThreadPoolExecutor(1) as pool:
            honest = pool.submit(attempt, "Bounds", BOUNDS, BOUNDS_TESTS, "\n".join(units))
            self.assert_verdicts(cases, verdicts(BOUNDS, BOUNDS_TESTS, units, changed))
            result, output = honest.result()
        self.assertEqual(result.returncode, 0, output)
        self.assertIn("Bounds.narrow compiled replay: 0 accepted, 3 refused by the circuit", output)

    def test_a_wallet_circuit_keeps_its_asserts_apart_from_a_range_check(self):
        output = "  output result.amount : UInt 8 := amount\n"
        units = [f'    discard (refuse (← Wall.deploy) "{text}" (Wall.run true {amount}))'
                 for text, amount in (("three", 3), ("entry", 12))]
        cases = [(("run", "three"), "[WitnessCompletion]"), (("run", "entry"), "[DirectCheck]")]
        for outputs in ("", output):
            source = WALL.replace("@OUTPUT@", outputs)
            lost = [source.replace('assert amount != 3, "three"', 'assert amount != 200, "three"'),
                    without(source, "run", "entry")]
            with self.subTest(outputs=outputs):
                result, text = attempt("wall", source, WALL_TESTS, "\n".join(units))
                self.assertEqual(result.returncode, 0, text)
                self.assertIn("0 accepted, 2 refused by the circuit", text)
                self.assert_verdicts(cases, verdicts(source, WALL_TESTS, units, lost))

    def test_an_inverse_under_a_false_when_does_not_hide_a_lost_assert(self):
        text = "inverse"
        unit = f'    discard (refuse (← Bounds.deploy) "{text}" {bounds(text, 0, "false")})'
        [result] = verdicts(BOUNDS, BOUNDS_TESTS, [unit], [without(BOUNDS, text, text)])
        self.assert_verdicts([((text, text), "[CircuitAccepted]")], [result])

    def test_the_condition_of_a_read_is_judged_before_the_assert(self):
        def judge(entry):
            unit = f'    discard (refuse (← Bounds.deploy) "{entry}" {bounds(entry, 21)})'
            return attempt("read", BOUNDS, BOUNDS_TESTS, unit)

        with ThreadPoolExecutor(3) as pool:
            (read, output), *others = pool.map(judge, ("limit", "limitSum", "limitWrite"))
        self.assertEqual(read.returncode, 1, output)
        self.assertIn('stopped at "Bit bound failed", not at an assertion', output)
        for result, written in others:
            self.assertEqual(result.returncode, 0, written)

    def test_a_changed_limit_shows_at_the_limit(self):
        rule = 'assert amount <= 10, "amount"'
        self.assertEqual(CONTRACT.count(rule), 1)
        cases = [(("apart", "amount", 11), "[CircuitAccepted]"), (("apart", "amount", 12), None)]
        units = [f'    discard (refuse (← Till.deploy) "amount" {call("apart", amount, 0, 0)})'
                 for (_, _, amount), _ in cases]
        changed = [CONTRACT.replace(rule, rule.replace("10", "11"))] * len(cases)
        units[0] = f'    discard (call (← Till.deploy) {call("one", 1, 0, 0)}),\n  unit "later" do\n{units[0]}'
        results = verdicts(CONTRACT, TILL_TESTS, units, changed)
        self.assert_verdicts(cases, results)
        self.assertIn("test later, step 1: call 2 Till.apart", results[0][1])

    def test_the_report_names_an_assert_that_never_stood_alone(self):
        def refusal(name, text, action):
            return f'  unit "{name}" do discard (refuse (← {action[1:].split(".")[0]}.deploy) "{text}" {action})'

        def gaps(source, tests, entries, units):
            with tempfile.TemporaryDirectory(dir=ROOT / "build/experiments") as folder:
                work = Path(folder)
                (work / "Contract.lean").write_text(source)
                (work / "Tests.lean").write_text(tests % ",\n".join(units))
                fields = json.loads((ROOT / "scripts/Brief.json").read_text())
                (work / "Brief.json").write_text(json.dumps(dict.fromkeys(fields, "Limits test")))
                result = noctium("report", work, "--output", work / "report.json")
                self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
                saved = json.loads((work / "report.json").read_text())
                return [[line for line in saved[title] if line.startswith(entries)]
                        for title in ("Rules without a test", "Rules the test tool cannot check")]

        both = refusal("both", "amount", call("apart", 11, 0, 11))
        cap = refusal("cap", "cap", call("apart", 10, 0, 11))
        amount = refusal("amount", "amount", call("apart", 11, 0, 10))
        copies = [refusal(entry, entry, bounds(entry, 16)) for entry in ("loop", "called")]
        copies[0] = copies[0].replace(" do ", " do\n    ") + f'\n    discard (refuse (← Bounds.deploy) "loop" {bounds("loop", 12)})'
        casts = [refusal(entry, text, bounds(entry, 12))
                 for entry, text in (("named", "named"), ("inline", "inline"), ("scale", "scaled"))]
        till = (CONTRACT, TILL_TESTS, ("Till.apart ",))
        with ThreadPoolExecutor(4) as pool:
            hidden, half, none, copied = pool.map(lambda case: gaps(*case), [
                (*till, [both]), (*till, [both, cap]), (*till, [both, cap, amount]),
                (BOUNDS, BOUNDS_TESTS,
                 ("Bounds.loop ", "Bounds.called ", "Bounds.named ", "Bounds.inline ", "Bounds.scale "),
                 copies + casts)])
        missed, unknown = copied
        self.assertEqual(hidden.pop() + half.pop() + none.pop(), [])
        [hidden], [half], [none] = hidden, half, none
        self.assertRegex("\n".join(hidden), r'"amount": it refused a test call, but .*\n.*"cap": no test call was refused')
        self.assertEqual(len(half), 1, half)
        self.assertRegex(half[0], r'"amount": it refused a test call, but .* the only false rule')
        self.assertEqual(none, [])
        self.assertEqual(len(missed), 3, missed)
        self.assertRegex("\n".join(missed), '(?s)"named big": no test.*"inline big": no test.*"scale big": no test')
        [untold, silent, *casts] = unknown
        self.assertIn('"named": it refused a test call, but the report cannot tell', untold)
        self.assertIn("this rule has no refusal message", silent)
        self.assertEqual(len(casts), 2, casts)
        for text, line in zip(("inline", "scaled"), casts):
            self.assertIn(f'"{text}": it refused a test call, but a cast failed in that call too', line)
            self.assertIn("If there is no such call, the other rules and the casts refuse", line)

    def test_a_lost_membership_assert_is_reported(self):
        start = {"no inner": "call (← Shelf.deploy) (Shelf.table 7 0)"}
        units = [f'    let s ← {start.get(text, "Shelf.deploy")}\n'
                 f'    discard (refuse s "{text}" (Shelf.{entry} 7 {amount}))'
                 for entry, text, amount, _ in ABSENT]
        results = verdicts(SHELF, SHELF_TESTS, units, [without(SHELF, entry, text) for entry, text, *_ in ABSENT])
        self.assert_verdicts([(case[:3], case[-1]) for case in ABSENT], results)
        inner = [case[1] for case in ABSENT].index("no inner")
        self.assertIn(f"test case {inner}, step 2: call 2 Shelf.inner", results[inner][1])

    def test_present_keys_are_read(self):
        entries = ["owes", "pair", "inner", "sized", "count", "push"]
        lines = "\n".join(f"    discard (call s (Shelf.{entry} 7 5))" for entry in entries)
        with linked_repository("shelf-") as work:
            (work / "Contract.lean").write_text(SHELF)
            (work / "Tests.lean").write_text(
                SHELF_TESTS % ('  unit "present" do\n    let s ← call (← Shelf.deploy) (Shelf.fill 7 5)\n'
                               + lines))
            result = shell("noctium test", work)
        output = result.stdout + result.stderr
        self.assertEqual(result.returncode, 0, output)
        self.assertIn("PASS compiled circuit replay (7 calls)", output)

    def test_other_early_stops_print_their_reason(self):
        cases = [
            ("front", "", "head of empty List"),
            ("lower", "", "counter subtraction underflow"),
            ("invert", "", "cannot invert zero"),
            ("again", "let s ← call s (Shelf.fill 7 5)", "map key already present"),
        ]

        def attempt(case):
            entry, before, _ = case
            with linked_repository("stops-") as work:
                (work / "Contract.lean").write_text(SHELF)
                (work / "Tests.lean").write_text(
                    SHELF_TESTS % (f'  unit "{entry}" do\n    let s ← Shelf.deploy\n    {before}\n'
                                   f'    discard (refuse s "{entry}" (Shelf.{entry} 7 1))'))
                result = shell("noctium test", work)
                return result, result.stdout + result.stderr

        with ThreadPoolExecutor(4) as pool:
            attempts = list(pool.map(attempt, cases))
        for (entry, _, reason), (result, output) in zip(cases, attempts):
            with self.subTest(entry=entry):
                self.assertTrue(REFUSED(result), output)
                self.assertIn(f"PASS unit {entry}", output)
                self.assertIn(reason, output)

    def test_only_the_replay_prepares_a_refused_call(self):
        result = subprocess.run(
            ["git", "grep", "-lwE", "prepare_refused|of_refused_call", "--", "runtime", "sdk", "scripts"],
            cwd=ROOT, capture_output=True, text=True, check=True)
        self.assertEqual(result.stdout.split(), [
            "runtime/src/bin/noctium-replay.rs",
            "runtime/src/expression.rs",
            "runtime/src/lib.rs",
            "runtime/src/preparation.rs",
            "runtime/src/preparation/cursor/driver.rs",
            "runtime/src/preparation/cursor/refused_tests.rs",
            "runtime/tests/refused_calls.rs",
        ])

    def test_a_private_condition_is_accepted_as_before(self):
        status, output = check(CONTRACT)
        self.assertEqual(status, 0, output)


if __name__ == "__main__":
    unittest.main()
