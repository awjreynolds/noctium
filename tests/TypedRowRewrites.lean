import Noctium.Compiler
import Noctium.Zkir.Row.Read

/-! The rewrites take and return typed rows. A circuit, a call and a migration print the same rows
as the JSON rewrites, and every row of the committed artifacts reads back. -/

open Lean Noctium Noctium.Backend
open Noctium.Backend.Zkir (Emitted LowerState optimizedRows)
open scoped Noctium

noctium_circuit twoRangeCasts where
  private amount : Native
  output first : UIntRange 200 := disclose(cast(UIntRange 200, amount))
  output second : UIntRange 200 := disclose(cast(UIntRange 200, amount))
end

noctium_contract TwoRangeCasts where
  entry convert uses twoRangeCasts arguments [amount] where
    return firstResult : UIntRange 200 := first
    return secondResult : UIntRange 200 := second
  end
end

private def less (result : String) (width : Nat := 8) : Emitted :=
  .row (.lessThan "%x" "0xc9" width result)

private def bits (operand : String) (width : Nat) : Emitted := .row (.bits operand width)

private def holds (operand : String) : Emitted := .row (.assert operand)

#guard optimizedRows .includingComparisons
    #[bits "%x" 8, less "%v0", holds "%v0", less "%v1", holds "%v1", less "%v2" 16] ==
  #[bits "%x" 8, less "%v0", holds "%v0", .row (.copy "%v0" "%v1"), holds "%v1", less "%v2" 16]

#guard optimizedRows .rangeAndAssertions
    #[bits "%x" 16, bits "%x" 8, bits "%x" 16, bits "0x01" 8, bits "0x01" 8, holds "%v0",
      holds "%v0", holds "0x01", holds "0x01", less "%v0", less "%v1", .refusal "no",
      .refusal "no"] ==
  #[bits "%x" 16, bits "%x" 8, bits "0x01" 8, bits "0x01" 8, holds "%v0", holds "0x01",
    holds "0x01", less "%v0", less "%v1", .refusal "no", .refusal "no"]

#guard optimizedRows .disabled #[less "%v0", less "%v1"] == #[less "%v0", less "%v1"]

example (migration : Migration) (rewrites : Zkir.Rewrites) :
    migration.lower rewrites = (do
      let ep := migration.entrypoint
      let plan ← migration.lowerPlan
      let nested ← Impact.nestPlan migration.nextState ep plan
      let (_, result) := (Zkir.lowerEntrypointBody ep nested).run {}
      let program := Zkir.ledgerCallProgram ep
        (Zkir.optimizedInstructions rewrites result.instructions)
      let expected ← Native.expectedEntrypointFromPlan nested ep
      let relation ← Zkir.validateProduced ep.span (Zkir.optimizedExpected rewrites expected)
        program
      pure (plan, relation)) := by
  simp only [LowerState.instructions, ← Zkir.optimizedRows_write]
  rfl

private def rowsOf (program : Json) : Except String (Array Json) :=
  Native.arrayField program "instructions"

private def printed (rows : Array Emitted) : Array Json :=
  (optimizedRows .includingComparisons rows).map Emitted.write

private def copies (rows : Array Json) : Array Json :=
  rows.filter fun row => (row.getObjValD "op") == toJson "copy"

private def pinnedCopy (first second : String) : Json :=
  Json.mkObj [("op", "copy"), ("val", toJson first), ("output", toJson second)]

private def circuitRows : Except String (Array Json × Array Json) := do
  let program ← (Zkir.lowerCircuit twoRangeCasts .includingComparisons).mapError (·.message)
  let state := ((Zkir.lowerBody (Passes.pruneCircuit twoRangeCasts)).run {}).2
  return (← rowsOf program, printed state.rows)

private def callRows : Except String (Array Json × Array Json) := do
  let some found := TwoRangeCasts.entrypoints.find? (·.name == "convert") | throw "no entry"
  let program ← (Zkir.lowerEntrypoint TwoRangeCasts.state found .includingComparisons).mapError
    (·.message)
  let pruned := Passes.pruneEntrypoint found
  let plan ← (Impact.lowerLedger TwoRangeCasts.state pruned).mapError (·.message)
  let state := ((Zkir.lowerEntrypointBody pruned plan).run {}).2
  return (← rowsOf program, printed state.rows)

#guard match circuitRows with
  | .ok (emitted, typed) => emitted == typed && copies emitted == #[pinnedCopy "%v0" "%v1"]
  | .error _ => _root_.Bool.false

#guard match callRows with
  | .ok (emitted, typed) => emitted == typed && copies emitted == #[pinnedCopy "%v0" "%v1"]
  | .error _ => _root_.Bool.false

private def readsBack (row : Json) : _root_.Bool :=
  match Noctium.Zkir.Row.read row with
  | .ok found => found.print Noctium.Zkir.Operand.text == row
  | .error _ => _root_.Bool.false

private def refusedWith (expected : String) (row : Emitted) : _root_.Bool :=
  match Noctium.Zkir.Row.read row.write with
  | .ok _ => _root_.Bool.false
  | .error message => message == expected

#guard readsBack (Emitted.write (bits "%x" (2 ^ 32 - 1)))
#guard refusedWith "expected a 32-bit unsigned integer" (bits "%x" (2 ^ 32))
#guard refusedWith "unsupported opcode noctium_invalid_lowering" (.refusal "no")

#eval show IO Unit from do
  let mut files := 0
  let mut rows := 0
  for path in ← System.FilePath.walkDir "runtime/tests/fixtures" do
    if path.extension == some "zkir" then
      files := files + 1
      let program ← IO.ofExcept (Json.parse (← IO.FS.readFile path))
      for row in ← IO.ofExcept (rowsOf program) do
        rows := rows + 1
        unless readsBack row do
          throw <| IO.userError s!"{path} has a row that does not read back: {row}"
  unless files ≥ 140 && rows ≥ 30000 do
    throw <| IO.userError s!"only {rows} rows in {files} files"
