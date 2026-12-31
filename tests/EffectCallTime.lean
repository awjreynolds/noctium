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
#guard verdict Ballot "vote" []
#guard verdict Ballot "tally" []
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

namespace ByteComparison

open Noctium Verification EffectCall

private def sample (word : Expr (.bytes 32)) : Entrypoint where
  name := "compare"
  circuit := {name := "args", inputs := [⟨"b", .uint 255, .«public», {}⟩]}
  effects := [.require (.eq (.bytesField (.persistentHash32 word) 1)
    (.cast .native (.ref (ty := .uint 255) "b")))]

private def literal : Expr (.bytes 32) :=
  .bytesLiteral 32 ([1, 2, 0, 0, 3] ++ List.replicate 26 0 ++ [4])

open OpenZeppelinPort.ConfidentialTokenNative in
#guard (literalRun 2 [1]).isNone && (literalRun 1 [256]).isNone

private def sliced : Expr (.bytes 32) :=
  .sliceBytes (.bytesLiteral 34 ([7, 1, 2, 0, 0, 3] ++ List.replicate 26 0 ++ [4, 8])) 1 33

open OpenZeppelinPort.ConfidentialTokenNative in
#guard (byteRun (fun x => locate [] 8 [] x) 8 (.sliceBytes literal 1 33)).isNone

open OpenZeppelinPort.ConfidentialTokenNative in
#guard (locate [] 8 [] (.sliceBytes (.toBytes32 (.cast .native (.uint 256 1))) 0 32)).isNone

private def padded (name : String) : Expr (.bytes 32) :=
  .concatBytes (.sliceBytes (.toBytes32 (.cast .native (.ref (ty := .uint 255) name))) 0 1)
    (.bytesLiteral 31 (List.replicate 31 0))

private def joined : Expr (.bytes 32) :=
  .concatBytes (.bytesLiteral 3 [1, 2, 0]) (.bytesLiteral 29 ([0, 3] ++ List.replicate 26 0 ++ [4]))

#guard (readExpr [] fuel [] (NativeExpression.toJson sliced)).isOk
#guard match readExpr [] fuel [] ((NativeExpression.toJson sliced).setObjVal! "end" (.num 35)) with
  | .error message => message == "invalid byte slice"
  | .ok _ => Bool.false
#guard (readExpr [] fuel [] (NativeExpression.toJson joined)).isOk
#guard match readExpr [] fuel [] ((NativeExpression.toJson joined).setObjVal! "leftLength" (.num 2)) with
  | .error message => message == "wrong operand type"
  | .ok _ => Bool.false

private def checkRows (state : List StateDecl) (call : Entrypoint) (choice : String)
    (words : Nat := 1) :
    Except String Unit := do
  let file ← (Backend.Zkir.lowerEntrypoint state call .rangeAndAssertions).mapError (·.message)
  let rows ← Backend.Native.arrayField file "instructions"
  let judge := fun (changed : Array Lean.Json) =>
    Reason.reasons state call (file.setObjVal! "instructions" (.arr changed)).compress.toUTF8.data.toList
  if let reason :: _ := judge rows then throw reason.text
  let refuse (fault : String) (changed : Array Lean.Json) (cause : Reason.Cause) :
      Except String Unit := do
    let [reason] := judge changed | throw s!"{call.name}: expected one reason for {fault}"
    unless reason.cause = cause do throw s!"{fault}: {reason.text}"
  let input := "%input_" ++ choice
  let some index := rows.findIdx? (fun row =>
    (row.getObjValAs? String "op").toOption == some "persistent_hash" &&
      ((Backend.Native.arrayField row "inputs").toOption.any fun args =>
        args.size == words * 2 && (words == 1 || args.contains (.str input))))
    | throw "missing hash"
  let row := rows[index]!
  let args ← Backend.Native.arrayField row "inputs"
  let change := fun args => rows.set! index (row.setObjVal! "inputs" (.arr args))
  let hi := args.size - 2
  let lo := args.size - 1
  refuse "changed high byte" (change (args.set! hi (.str "0x05"))) .missing
  refuse "swapped limbs" (change ((args.set! hi args[lo]!).set! lo args[hi]!)) .missing
  if words == 3 then
    let other := if choice == "choiceA" then "%input_choiceB" else "0x00"
    refuse "wrong choice" (change (args.set! lo (.str other))) .missing
  refuse "short hash input" (change args.pop) .circuitFile
  let some range := rows.findIdx? (fun r =>
    (r.getObjValAs? String "op").toOption == some "constrain_bits" &&
    (r.getObjValAs? String "val").toOption == some input)
    | throw "missing input range"
  refuse "lost byte range" (rows.eraseIdx! range) .missing
  if args[hi]! == .str "0x04" then
    let some i := rows.findIdx? (fun r => (r.getObjValAs? String "op").toOption == some "mul" &&
        (r.getObjValAs? String "b").toOption == some "0x03") | throw "missing packing row"
    refuse "changed packed byte" (rows.set! i (rows[i]!.setObjVal! "b" (.str "0x06"))) .missing

run_cmd
  for word in [literal, sliced, padded "b", joined] do
    if let .error message := checkRows [] (sample word) "b" then throwError message

private def ballotPlan (call : Entrypoint) : Except String Unit := do
  let file ← (Backend.Zkir.lowerEntrypoint Ballot.state call .rangeAndAssertions).mapError (·.message)
  let circuit := file.compress.toUTF8.data.toList
  let [plan] := writtenPlans `Ballot Ballot.constructor Ballot.state call | throw "expected one plan"
  let matchesPlan := fun (raw : Lean.Json) =>
    checkPlan `Ballot Ballot.constructor Ballot.state call circuit raw.compress.toUTF8.data.toList
  unless matchesPlan plan do throw s!"{call.name}: plan refused"
  let ops ← Backend.Native.arrayField plan "operations"
  let some index := ops.findIdx? (fun op =>
    (op.getObjValAs? String "op").toOption == some "blockTimeCompare") | throw "missing deadline"
  let op := ops[index]!
  let changed := op.setObjVal! "before" (.bool (!(← op.getObjValAs? _root_.Bool "before")))
  if matchesPlan (plan.setObjVal! "operations" (.arr (ops.set! index changed))) then
    throw s!"{call.name}: reversed deadline accepted"

run_cmd
  for call in Ballot.entrypoints do
    if let .error message := ballotPlan call then throwError message
    let names := if call.name == "vote" then ["choice"] else ["choiceA", "choiceB"]
    for name in names do
      if let .error message := checkRows Ballot.state call name 3 then throwError message

end ByteComparison
