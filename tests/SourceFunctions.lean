import Noctium.Compiler

open Noctium Lean
open scoped Noctium

namespace SourceFunctions

noctium_function smaller(a : UInt 8, b : UInt 16) : Bool where
  return a < b
end

noctium_function guarded(flag : Bool) : Bool where
  if flag then
    for i in 0 ..< 2 do
      let checked := flag
      assert checked, "inside loop"
    end
  else
    assert flag, "disabled"
  end
  return flag
end

noctium_witness_circuit compare with smaller, guarded where
  public a : UInt 8
  public b : UInt 16
  let ok := smaller(a, b)
  assert guarded(ok), "expected a smaller left operand"
end

#guard smaller.exports.isEmpty
#guard guarded.exports.isEmpty
#guard compare.__observation.assertionDiagnostics.map (·.message) ==
  ["expected a smaller left operand", "inside loop", "disabled"]

private def ctx : EvalContext :=
  {modulus := Field.modulus, poseidon2 := fun _ _ _ => .error "unused"}

run_cmd do
  for (a, b) in [(0, 0), (0, 65535), (255, 255), (255, 0), (255, 256), (7, 6), (6, 7)] do
    unless (compare.run ctx [("a", .uint 255 a), ("b", .uint 65535 b)]).isOk == decide (a < b) do
      throwError "wrong function result for {a}, {b}"
  logInfo "passed seven source calls with a branch and a loop"

/-- error: readable witness expression type mismatch -/
#guard_msgs in
noctium_function wrong(a : UInt 8) : Bool where
  return a
end

/-- error: no compatible helper overload 'smaller' -/
#guard_msgs in
noctium_witness_circuit missing with smaller where
  public x : UInt 8
  output y : Bool := smaller(x)
end

/-- error: function inputs and result belong in the signature -/
#guard_msgs in
noctium_function extra(x : Bool) : Bool where
  public y : Bool
  return y
end

noctium_circuit amounts where
  public first : Native
  public second : Native
  public enabled : Bool
end

noctium_contract Accumulator where
  cell total : Native
  constructor(initial : Native) where initialize total := initial end
  noctium_function accumulate(delta : Native) : Unit where
    read total as current
    assert boolNot(eq(delta, 0)), "zero delta"
    write total := add(current, delta)
  end
  noctium_function difference(x : Native, y : Native) : Unit where
    write total := sub(x, y)
  end
  entry applyBoth uses amounts where
    accumulate(first)
    if enabled then { accumulate(second) } else { }
  end
  entry subtract uses amounts where
    difference(second, first)
  end
end

private def accumulated (second : Nat) (enabled : _root_.Bool) : Option Nat := do
  let some ep := Accumulator.entrypoints.find? (·.name == "applyBoth") | none
  let (_, state) ← (ep.run ctx [("first", .native 3), ("second", .native second),
    ("enabled", .bool enabled)] {cells := [("total", .native 10)]}).toOption
  let some (.native value) := state.cells.lookup "total" | none
  return value

#guard accumulated 7 _root_.Bool.true == some 20
#guard accumulated 0 _root_.Bool.false == some 13
#guard accumulated 0 _root_.Bool.true == none

/-- error: Noctium expression type mismatch. Expected Native, found Bool.
help: Supply a Native expression here. -/
#guard_msgs in
noctium_contract WrongArgument where
  cell total : Native
  noctium_function store(x : Native) : Unit where
    write total := x
  end
  entry applyOne uses amounts where store(enabled) end
end

/-- error: unknown Noctium value 'first' -/
#guard_msgs in
noctium_contract Capture where
  cell total : Native
  noctium_function store() : Unit where
    write total := first
  end
  entry applyOne uses amounts where end
end

run_cmd do
  let .ok plan := Control.compileTypedWithLimits {} compare.__program
    "noctium.witness-circuit.SourceFunctions.compare.v1"
    | throwError "failed to lower function control"
  unless plan.compress.contains "inside loop" && plan.compress.contains "disabled" do
    throwError "lost a function assertion in control"
  let some (_, _, rows) := (assertionRegistry.getState (← getEnv)).find? fun row =>
    row.1 == ``Accumulator && row.2.1 == some "applyBoth" | throwError "missing function assertions"
  unless rows.length == 2 && rows.all (fun row =>
      (row.getObjVal? "message").toOption == some (.str "zero delta")) do
    throwError "expected one assertion per ledger call"
  let some ep := Accumulator.entrypoints.find? (·.name == "subtract") | throwError "missing subtract"
  let .ok (_, state) := ep.run ctx [("first", .native 3), ("second", .native 7),
    ("enabled", .bool _root_.Bool.true)] {cells := [("total", .native 10)]}
    | throwError "failed subtract"
  let some (.native 4) := state.cells.lookup "total" | throwError "swapped ledger arguments"
  logInfo "passed repeated and guarded ledger calls, local scope and assertion messages"

noctium_uint_type Amount := UInt 8
noctium_uint_type Count := UInt 8

noctium_function keep(x : Amount) : Amount where
  return x
end

noctium_witness_circuit same with keep where
  public x : Amount
  output y : Amount := disclose(keep(x))
end

/-- error: nominal UInt helper arguments require the declared alias or an explicit cast (SourceFunctions.Count and SourceFunctions.Amount) -/
#guard_msgs in
noctium_witness_circuit mixed with keep where
  public x : Count
  output y : Amount := disclose(keep(x))
end

/-- error: ledger function argument count mismatch -/
#guard_msgs in
noctium_contract MissingArgument where
  cell total : Native
  noctium_function store(x : Native) : Unit where
    write total := x
  end
  entry applyOne uses amounts where store() end
end

/-- error: nested ledger function calls are unsupported -/
#guard_msgs in
noctium_contract Recursive where
  noctium_function again() : Unit where again() end
  entry applyOne uses amounts where again() end
end

noctium_function reversed(x : UInt 8, y : UInt 16) : Bool with smaller where
  return boolNot(smaller(x, y))
end

noctium_witness_circuit nestedCall with reversed where
  public x : UInt 8
  public y : UInt 16
  assert reversed(x, y), "reversed"
end

#guard (nestedCall.run ctx [("x", .uint 255 3), ("y", .uint 65535 2)]).isOk
#guard match nestedCall.run ctx [("x", .uint 255 2), ("y", .uint 65535 3)] with
  | .error message => message == "circuit constraint failed"
  | .ok _ => _root_.Bool.false

/-- undisclosed private parameter 'x' -/
#guard_msgs (substring := true) in
noctium_witness_circuit leak with smaller where
  private x : UInt 8
  public y : UInt 16
  output leaked : Bool := smaller(x, y)
end

end SourceFunctions
