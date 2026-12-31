import proofs.EffectCallLine
import tests.EntryReasonForms

/-! Every cause of a refusal has a case here. The change of the named thing gives a match. -/
namespace EntryReasons

open Lean Noctium Verification EffectCall
open EffectCall.Reason (Cause)

/-- One entry with its state and a change of the files that the compiler writes. -/
structure Given where
  contract : Contract
  name : String
  call : Entrypoint → Entrypoint := id
  state : List StateDecl → List StateDecl := id
  rows : Array Json → Array Json := id
  header : Json → Json := id
  plan : Json → Json := id
  /-- A change of the contract after the compiler wrote the files. -/
  later : Entrypoint → Entrypoint := id

def Given.found (g : Given) : Except String (List Reason.Reason) := do
  let some call := g.contract.entrypoints.find? (·.name == g.name) | throw s!"no entry {g.name}"
  let call := g.call call
  let state := g.state g.contract.state
  let file ← (Backend.Zkir.lowerEntrypoint state call .rangeAndAssertions).mapError (·.message)
  let rows ← Backend.Native.arrayField file "instructions"
  let bytes (json : Json) := json.compress.toUTF8.data.toList
  let circuit := bytes (g.header (file.setObjVal! "instructions" (.arr (g.rows rows))))
  let plans := writtenPlans `Case g.contract.constructor state call
  let plan := bytes (g.plan (plans.headD .null))
  return Reason.compare `Case g.contract.constructor state (g.later call) circuit plan

structure Case where
  cause : Cause
  /-- Words that the reason must have. -/
  words : List String
  refused : Given
  changed : Given

private def op (row : Json) : String := (row.getObjValAs? String "op").toOption.getD ""

/-- Changes the first row with this instruction. -/
private def atRow (name : String) (f : Json → List Json) (rows : Array Json) : Array Json :=
  match rows.findIdx? (op · == name) with
  | some i => rows.extract 0 i ++ (f rows[i]!).toArray ++ rows.extract (i + 1) rows.size
  | none => #[]

private def account : Expr (.uint 255) := .ref "account"

/-- Adds zero to a value this many times. -/
private def deep : Nat → Expr .native
  | 0 => .cast .native account
  | n + 1 => .add (deep n) (.native (n + 1))

private def writeDeep (n : Nat) (call : Entrypoint) : Entrypoint :=
  { call with
    circuit := { call.circuit with outputs := [⟨"sum", .native, deep n, {}⟩] }
    effects := [], effectGuards := [], effectSpans := [] }

/-- Marks an input as a private value of the caller. -/
private def markPrivate (call : Entrypoint) : Entrypoint :=
  { call with circuit := { call.circuit with privateOrigins := [("amount", .parameter)] } }

/-- Gives the circuit one output, a hash with this domain. -/
private def writeHash (domain : Nat) (call : Entrypoint) : Entrypoint :=
  { call with circuit := { call.circuit with
      outputs := [⟨"mix", .native, .poseidon2 domain (.cast .native account) (.native 0), {}⟩] } }

/-- Returns this many unused cells. -/
private def spare (n : Nat) : List StateDecl :=
  (List.range n).map fun i => {name := s!"extra{i}", kind := .cell .bool}

private def narrow : Given := { contract := Values, name := "narrow" }
private def tell : Given := { contract := Values, name := "tell" }
private def single : Given := { contract := Values, name := "single" }

#eval show IO Unit from do
  for contract in [Walk, Known, Cast] do
    for name in ["withdraw", "changed"] do
      let reasons ← IO.ofExcept (Given.found { contract, name })
      unless reasons.isEmpty do
        throw (IO.userError s!"{contract.name}.{name}: {reasons.map (·.text)}")

private def changeAmount (key replacement : String) (rows : Array Json) : Array Json := Id.run do
  let mut seen := Bool.false
  for row in rows, i in [:rows.size] do
    if op row == "cond_select" && (row.getObjVal? "a").toOption == some (.str "%input_amount") then
      if seen then return rows.set! i (row.setObjVal! key (.str replacement))
      seen := Bool.true
  return rows

#eval show IO Unit from do
  for (key, value) in [("a", "%input_account"), ("b", "0x01"), ("bit", "0x01")] do
    let g : Given := { contract := Walk, name := "withdraw", rows := changeAmount key value }
    let reasons ← IO.ofExcept g.found
    if reasons.isEmpty then throw (IO.userError s!"accepted a changed {key} on the second amount")

def cases : List Case := [
  ⟨.valueType, ["`step`", "UIntRange 300"], { contract := Values, name := "wide" }, narrow⟩,
  ⟨.constantCondition, ["`write total`", "`true`"], { contract := Values, name := "constant" },
    { contract := Values, name := "flagged" }⟩,
  ⟨.repeated, ["`write total`", "`account < 9` again for each ledger instruction"],
    { contract := Values, name := "conditional" }, { contract := Values, name := "flagged" }⟩,
  ⟨.form, ["`write last`", "reverseBytes32"], { contract := Values, name := "joined" }, single⟩,
  ⟨.statement, ["`emitEvent(unshieldedMint)`", "payload bytes"],
    { contract := Values, name := "announce" }, { contract := Values, name := "quiet" }⟩,
  ⟨.address, ["`readSelf`"], { contract := Values, name := "self" },
    { contract := Values, name := "other" }⟩,
  ⟨.unusedTime, ["`blockTimeBefore(limit) or blockTimeAtOrAfter(limit)`"], { contract := Timed, name := "unused" },
    { contract := Timed, name := "used" }⟩,
  ⟨.state, ["`label`", "OpaqueString"], { contract := Stored, name := "mark" },
    { contract := Stored, name := "mark", state := fun s => s.filter (·.name != "label") }⟩,
  ⟨.fieldCount, ["`extra13`", "at most 15"],
    { narrow with state := (· ++ spare 14) }, { narrow with state := (· ++ spare 13) }⟩,
  ⟨.nested, ["more than 64 levels"], { narrow with call := writeDeep 70 },
    { narrow with call := writeDeep 9 }⟩,
  ⟨.sameName, ["`total`"], { narrow with state := fun s => s ++ s.take 1 }, narrow⟩,
  ⟨.circuitFile, ["cannot read"], { narrow with header := fun _ => .null }, narrow⟩,
  ⟨.callArguments, ["another contract"],
    { narrow with header := (·.setObjVal! "inputs" (.arr #[.str "x"])) }, narrow⟩,
  ⟨.callResult, ["scalars"],
    { narrow with header := (·.setObjVal! "outputs" (.arr #[.str "Point<Jubjub>"])) }, narrow⟩,
  ⟨.missing, ["`account`", "range check"],
    { narrow with rows := atRow "constrain_bits" fun _ => [] }, narrow⟩,
  ⟨.instruction, ["`write total`"],
    { narrow with rows := fun rows => (atRow "impact" (fun _ => []) rows.reverse).reverse }, narrow⟩,
  ⟨.extra, ["range check of `account` to 7 bits"],
    { narrow with rows := atRow "constrain_bits" fun row => [row, row.setObjVal! "bits" (toJson 7)] },
    narrow⟩,
  ⟨.input, ["reads other values"],
    { narrow with rows := atRow "constrain_bits" fun row =>
      [row, .mkObj [("op", "private_input"), ("guard", .null), ("output", "%spare"),
        ("type", "Scalar<BLS12-381>")]] }, narrow⟩,
  ⟨.returned, ["other values"],
    { tell with rows := atRow "output" fun row =>
      [row.setObjVal! "vals" (.arr #[.str "%input_account"])] }, tell⟩,
  ⟨.inside, ["`amount - account` in `persistentHashNative(amount - account)`"],
    { contract := Hashed, name := "part" }, { contract := Hashed, name := "partAlways" }⟩,
  ⟨.inactive, ["`persistentHashNative(amount)`", "condition is false"],
    { contract := Hashed, name := "whole" }, { contract := Hashed, name := "wholeAlways" }⟩,
  ⟨.disclosure, ["disclos"], { narrow with later := markPrivate }, narrow⟩,
  ⟨.source, ["noncanonical Poseidon domain"],
    { narrow with call := writeHash 1, later := writeHash (1 + Field.modulus) },
    { narrow with call := writeHash 1 }⟩,
  ⟨.plan, ["ledger plan"], { narrow with plan := (·.setObjVal! "operations" (.arr #[])) }, narrow⟩]

private def contains (text part : String) : _root_.Bool := (text.splitOn part).length > 1

private def refusals (c : Case) : Except String Unit := do
  let reasons ← c.refused.found
  unless reasons.any fun r => r.cause == c.cause && c.words.all (contains r.text) do
    throw s!"{repr c.cause}: {reasons.map (·.text)}"
  let after ← c.changed.found
  unless after.isEmpty do throw s!"{repr c.cause}, changed: {after.map (·.text)}"

#eval show IO Unit from cases.forM fun c => IO.ofExcept (refusals c)

#guard [("blockTimeBefore", Bool.true), ("blockTimeAtOrAfter", Bool.true),
  ("blockTimeAfter", Bool.false), ("blockTimeAtOrBefore", Bool.false)].all fun (word, before) =>
    let (test, opposite) := Reason.timeTests before
    let both := s!"{test}(limit) or {opposite}(limit)"
    Reason.writtenTest s!"{word}(limit) as late\n{opposite}(limit) {test}(limit)" both == s!"{word}(limit)" &&
      Reason.writtenTest "" both == both

/-- Returns the causes without a case. -/
def untested : List Cause := Cause.all.filter fun cause => !cases.any (·.cause == cause)

#guard untested.isEmpty

#guard Cause.all.all fun cause => (cause.text "it").length > 20

end EntryReasons
