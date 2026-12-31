import tests.EntryVerdicts
import tests.DeadlineUses
import examples.Escrow.Contract
import examples.Ballot.Contract
import contracts.NativeContractAddress
import contracts.NativeBlockTime

namespace DeadlineTest

open Noctium Verification EffectCall

/-- Emits a circuit for the entry using the same rewrites as the example build. -/
private def emit (state : List StateDecl) (call : Entrypoint) : Lean.Json :=
  (Backend.Zkir.lowerEntrypoint state call .rangeAndAssertions).toOption.getD .null

/-- Serializes a circuit as the compiler writes it. -/
private def bytes (file : Lean.Json) : List UInt8 := (file.pretty ++ "\n").toUTF8.data.toList

/-- Returns the kind of each reason against a circuit. -/
private def kinds (decls : List StateDecl) (call : Entrypoint) (file : List UInt8) : List String :=
  (Reason.reasons decls call file).map (·.kind)

/-- Checks the actual entry and all its reported reasons. -/
private def verdict (contract : Contract) (name : String) (expected : List String) : _root_.Bool :=
  contract.entrypoints.any fun call =>
    let file := bytes (emit contract.state call)
    call.name == name && checkAt contract.state call file == expected.isEmpty &&
      kinds contract.state call file == expected

#guard verdict Escrow "release" []
#guard verdict Escrow "refund" []
#guard verdict Ballot "vote" ["expression concatBytes", "expression sliceBytes", "expression bytes"]
#guard verdict Ballot "tally" ["expression concatBytes", "expression sliceBytes", "expression bytes"]
#guard verdict NativeBlockTime "checkTime" []
#guard verdict Door "conditionOnly" []
#guard verdict Door "operandOnly" []
#guard verdict Door "absentKeyOnly" []

/-- Compares the new check with the contextual check for a matching circuit. -/
private def onlyContext (decls : List StateDecl) (call : Entrypoint) : _root_.Bool :=
  let file := bytes (emit decls call)
  checkIn decls call file && !checkAt decls call file

#guard NativeContractAddress.entrypoints.any (onlyContext NativeContractAddress.state)

/-- Two cells share a type so either is a valid source for a comparison. -/
private def cells : List StateDecl :=
  ["deadline", "other"].map fun name => {name, kind := .cell (.uint (2 ^ 64 - 1))}

/-- The caller supplies a bit distinct from the ledger read. -/
private def window (slot : String) (before : _root_.Bool := Bool.true)
    (limit : Expr (.uint (2 ^ 64 - 1)) := .ref "limit") : Entrypoint where
  name := "enter"
  circuit := {name := "args", inputs := [⟨"answer", .bool, .«public», {}⟩]}
  effects := [.readCell slot "limit" (.uint (2 ^ 64 - 1)),
    .blockTimeCompare "early" before limit, .require (.ref "early")]

/-- Reads the deadline and requires the block to precede it. -/
private def original : Entrypoint := window "deadline"

/-- Finds all mismatched ledger instructions after decoding and locating the source rows. -/
private def mismatches (file : Lean.Json) : Option (List Nat) := do
  let steps ← (circuitRows (bytes file)).toOption
  let p ← compileParts steps cells original
  let actual := steps.filterMap impactRow
  guard (p.items.length == actual.length)
  return ((p.items.zip actual).zipIdx.filterMap fun ((expected, row), i) =>
    if tied steps [expected] [row] then none else some i)

/-- Requires the alternate circuit to pass against its own source and fail at specific instructions. -/
private def refused (other : Entrypoint) (indices : List Nat) : _root_.Bool :=
  let file := emit cells other
  checkAt cells other (bytes file) && !checkAt cells original (bytes file) &&
    mismatches file == some indices

#guard refused (window "deadline" (before := Bool.false)) [5, 6, 7]
#guard refused (window "deadline" (limit := .uint _ 11)) [7]
#guard refused (window "other") [3]

/-- Drops the assertion but keeps the time read and its transcript. -/
private def unused : Entrypoint := { original with effects := original.effects.take 2 }

#guard onlyContext cells unused
#guard kinds cells unused (bytes (emit cells unused)) == ["unused block time comparison"]
#guard !checkAt cells original (bytes (emit cells unused))

/-- Wires the caller's bit to the ledger comparison and leaves the asserted bit free of replay. -/
private def detached : Lean.Json := Id.run do
  let file := emit cells original
  let .ok rows := Backend.Native.arrayField file "instructions" | return .null
  let changed := rows.map fun row =>
    if (row.getObjValAs? String "bit").toOption == some "%input_early" then
      row.setObjVal! "bit" (.str "%input_answer")
    else row
  return file.setObjVal! "instructions" (.arr changed)

#guard mismatches (emit cells original) == some []
#guard checkAt cells original (bytes (emit cells original))
#guard mismatches detached == some [9]
#guard !checkAt cells original (bytes detached)

/-- Evaluates the typed source with a deadline of ten and either caller bit. -/
private def opens (second : Nat) (answer : _root_.Bool) : _root_.Bool :=
  let ctx : EvalContext := {
    modulus := Field.modulus
    blockTimeSeconds := some second
    poseidon2 := fun _ _ _ => .error "unused" }
  let state : LedgerState := {cells := [("deadline", .uint (2 ^ 64 - 1) 10),
    ("other", .uint (2 ^ 64 - 1) 20)]}
  (outcome cells original ctx state [("answer", .bool answer)]).isSome

#guard [Bool.false, Bool.true].all fun answer =>
  [0, 9, 10, 11, 2 ^ 64 - 1].map (opens · answer) ==
    [Bool.true, Bool.true, Bool.false, Bool.false, Bool.false]

run_cmd
  for root in [``iff_source_at, ``decides_at] do
    for ax in ← Lean.collectAxioms root do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unapproved axiom {ax} in {root}"

end DeadlineTest
