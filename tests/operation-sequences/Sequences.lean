import Noctium.Passes
import Noctium.Verification.GenericStateOps
import Noctium.Verification.GenericStateEncoding
import examples.PrivateClaim
import examples.EligibilityEscrowComposition
import examples.openzeppelin.ConfidentialToken

/- Run fixed public sequences through the source entrypoints. This file imports
the contracts and the general scalar ledger model, so it still runs after an edit
breaks the proofs of a contract.

Poseidon results come from the fixture's table. The native run recomputes that
table. Token curve and Bytes32 hash results are arithmetic stand-ins, so token
rows report acceptance and public counters only. A failure outside the listed
refusals stops the run.

A trace job evaluates the ledger instructions of the compiled plan instead. Its
token calls use SHA-256 and the Jubjub group law, and the inputs come from the
native run. -/
namespace OperationSequences
open Noctium Verification

abbrev Result := Except String

private def text (object : Lean.Json) (key : String) : Result String := object.getObjValAs? String key

private def number (object : Lean.Json) (key : String) : Result Nat := do
  let some n := (← text object key).toNat? | throw s!"invalid number: {key}"
  return n

private def decimal (n : Nat) : Lean.Json := Lean.toJson (toString n)

private def items (object : Lean.Json) (key : String) : Result (List Lean.Json) := do
  return (← (← object.getObjVal? key).getArr?).toList

private abbrev Table := List (List Nat × Nat)

private def table (input : Lean.Json) : Result Table := do
  (← items input "hashes").mapM fun row => do
    let words ← (← items row "words").mapM fun word => do
      let some n := (← word.getStr?).toNat? | throw "invalid hash word"
      return n
    return (words, ← number row "digest")

private def missingHash : String := "hash request outside the fixture"

private def poseidon (hashes : Table) (words : List Nat) : Result Nat :=
  match hashes.lookup words with
  | some digest => .ok digest
  | none => .error missingHash

private def context (hashes : Table) : EvalContext := {
  modulus := Field.modulus
  poseidon2 := fun domain left right => poseidon hashes [domain, left, right]
  transientHash := poseidon hashes }

/-- Policy refusals. Any other evaluator error means the harness is wrong. -/
private def refusals : List String :=
  ["circuit constraint failed", "state transition guard failed", "state map key already present",
    "scalar conversion exceeds unsigned bound", "child differs from the source claim"]

private def attempt {State : Type} (before : State) (result : Result State) :
    Result (_root_.Bool × State) :=
  match result with
  | .ok after => .ok (Bool.true, after)
  | .error message =>
    if refusals.contains message then .ok (Bool.false, before) else .error message

private def entrypoint (contract : Contract) (name : String) : Result Entrypoint := do
  let some found := contract.entrypoints.find? (·.name == name) | throw s!"missing entrypoint: {name}"
  return found

private def cellNamed (state : LedgerState) (name : String) : Result Value := do
  let some value := state.cells.lookup name | throw s!"missing cell: {name}"
  return value

/-- Thread one state through every step and report a row after each. -/
private def runSteps {State : Type} (initial : State) (steps : List Lean.Json)
    (call : State → Nat → Lean.Json → Result State)
    (observe : State → Lean.Json → Result (List (String × Lean.Json))) : Result Lean.Json := do
  let mut state := initial
  let mut rows := #[]
  for (step, ordinal) in steps.zipIdx do
    let (accepted, next) ← attempt state (call state ordinal step)
    state := next
    rows := rows.push (Lean.Json.mkObj (("accepted", Lean.toJson accepted) :: (← observe state step)))
  return .arr rows

/-! Private claim -/

private def claimCall (hashes : Table) (state : LedgerState) (step : Lean.Json) :
    Result LedgerState := do
  let native := fun name => return (name, Value.native (← number step name))
  let flag := fun name => return (name, Value.bool (← step.getObjValAs? _root_.Bool name))
  let env ← ["root", "campaign", "suppliedNullifier", "secret", "sibling0", "sibling1"].mapM native
  let directions ← ["direction0", "direction1"].mapM flag
  let claim ← entrypoint PrivateClaim "claim"
  let (outputs, after) ← claim.run (context hashes) (env ++ directions) state
  unless outputs == [("nullifier", .native (← number step "suppliedNullifier"))] do
    throw "unexpected claim output"
  return after

private def claimObserve (initial state : LedgerState) (step : Lean.Json) :
    Result (List (String × Lean.Json)) := do
  unless state.cells == initial.cells do throw "claim configuration changed"
  let some entries := state.maps.lookup "spent" | throw "missing spent map"
  let spent := entries.lookup (.native (← number step "suppliedNullifier"))
  unless entries.all (·.2 == .bool Bool.true) do throw "unexpected spent value"
  return [("nullifierSpent", Lean.toJson spent.isSome), ("spentCount", decimal entries.length)]

private def claimState (initial : Lean.Json) : Result LedgerState := do
  return {
    cells := [("acceptedRoot", .native (← number initial "acceptedRoot")),
      ("campaignId", .native (← number initial "campaignId"))]
    maps := [("spent", [])] }

private def runClaim (hashes : Table) (initial : Lean.Json) (steps : List Lean.Json) :
    Result Lean.Json := do
  let state ← claimState initial
  runSteps state steps (fun state _ step => claimCall hashes state step) (claimObserve state)

/-! Composed eligibility and escrow pilot -/

private def registryAddress : List Nat := List.range 32
private def u64Max : Nat := 2 ^ 64 - 1

private abbrev Owners := LedgerState × LedgerState

/-- Both owners commit or neither does. The host compares the separately opened
child call with the claim the vault source evaluates. -/
private def escrowCall (hashes : Table) (owners : Owners) (step : Lean.Json) : Result Owners := do
  let ctx := context hashes
  let beneficiary ← number step "beneficiary"
  let tag ← number step "tag"
  let shared := [("beneficiary", Value.native beneficiary), ("tag", .native tag)]
  let authorize ← entrypoint EligibilityRegistry "authorize"
  let (_, registry) ← authorize.run ctx
    (shared ++ [("credential", .native (← number step "credential"))]) owners.1
  let release ← entrypoint EscrowVault "release"
  let inputs := ("opening", .native (← number step "opening")) :: shared
  let outputs ← release.circuit.run ctx inputs
  let prior := release.effects.takeWhile fun | .claimContractCall .. => Bool.false | _ => Bool.true
  let .claimContractCall target selector commitment :: rest := release.effects.drop prior.length
    | throw "missing child claim"
  let (env, vault) ← runEffectsWithEnv ctx prior (outputs ++ inputs) owners.2
  let child ← poseidon hashes [← number step "childOpening", beneficiary, tag]
  unless (← target.eval ctx env) == registryAddress &&
      (← selector.eval ctx env) == EntryPointHash.hash authorize.name &&
      (← commitment.eval ctx env) == child do
    throw "child differs from the source claim"
  let (_, vault) ← runEffectsWithEnv ctx rest env vault
  return (registry, vault)

private def escrowObserve (owners : Owners) : Result (List (String × Lean.Json)) := do
  let .bool used ← cellNamed owners.1 "used" | throw "invalid used flag"
  let .uint _ locked ← cellNamed owners.2 "locked" | throw "invalid locked amount"
  let .uint _ credited ← cellNamed owners.2 "credited" | throw "invalid credited amount"
  let .native payee ← cellNamed owners.2 "payee" | throw "invalid payee"
  return [("used", Lean.toJson used), ("locked", decimal locked), ("credited", decimal credited),
    ("payee", decimal payee)]

private def escrowStates (initial : Lean.Json) : Result Owners := do
  let registry : LedgerState := {cells := [
    ("eligibleBeneficiary", .native (← number initial "eligibleBeneficiary")),
    ("eligibilityTag", .native (← number initial "eligibilityTag")), ("used", .bool Bool.false)]}
  let vault : LedgerState := {cells := [("registry", .bytes 32 registryAddress),
    ("locked", .uint u64Max (← number initial "locked")), ("credited", .uint u64Max 0),
    ("payee", .native 0)]}
  return (registry, vault)

private def runEscrow (hashes : Table) (initial : Lean.Json) (steps : List Lean.Json) :
    Result Lean.Json := do
  runSteps (← escrowStates initial) steps (fun owners _ step => escrowCall hashes owners step)
    (fun owners _ => escrowObserve owners)

/-! Confidential token -/

private def u128Max : Nat := 2 ^ 128 - 1
private def word (n : Nat) : List Nat := n :: List.replicate 31 0
private def account : Value := .bytes 32 (word 7)

private def tokenContext : EvalContext := {
  modulus := Field.modulus
  poseidon2 := fun _ _ _ => .error "unexpected Poseidon call"
  persistentHash32 := fun bytes =>
    if bytes.length == 128 then .ok (word (if bytes[39]? == some 98 then 2 else 3)) else .ok (word 7)
  jubjub := {
    pointValid := fun _ => .ok ()
    fromCoordinates := fun x y => .ok (x, y)
    mulGenerator := fun k => .ok (k, 2 * k)
    mul := fun p k => .ok (p.1 * k, p.2 * k)
    add := fun p q => .ok (p.1 + q.1, p.2 + q.2) } }

private def token (name : String) : Result Entrypoint :=
  entrypoint OpenZeppelinPort.ConfidentialToken name

private def accountEntry (state : LedgerState) (name : String) : Result (Option LedgerValue) := do
  let some (.map entries) := state.trees.lookup name | throw s!"missing map: {name}"
  return entries.lookup account

private def unregistered : LedgerState := {
  cells := [("initialized", .bool Bool.true), ("totalSupply", .uint u128Max 0),
    ("name", .opaqueString "Sequence token"), ("symbol", .opaqueString "SEQ"),
    ("decimals", .uint 255 18)]
  trees := ["encryptionKeys", "balances", "pending", "memos", "creditEpochs", "escrow",
    "escrowSpendEpochs"].map fun name => (name, .map []) }

private def registered : Result LedgerState := do
  let (_, state) ← (← token "registerWithKey").run tokenContext
    [("accountId", account), ("pk", .jubjubPoint 7 14), ("$helper2", .bytes 32 (word 11)),
      ("$helper4", .bytes 32 (word 13))] unregistered
  return state

/-- The current key and ciphertext come from the state the call starts from. -/
private def mintCall (state : LedgerState) (ordinal : Nat) (step : Lean.Json) :
    Result LedgerState := do
  let some (.composite _ [.native x, .native y]) ← accountEntry state "encryptionKeys"
    | throw "missing registered key"
  let some (.composite _ [.native a, .native b, .native c, .native d]) ← accountEntry state "pending"
    | throw "missing pending ciphertext"
  let (_, after) ← (← token "mint").run tokenContext
    [("recipient", account), ("value", .uint u128Max (← number step "value")),
      ("recipientPk", .jubjubPoint x y), ("previousC1X", .native a), ("previousC1Y", .native b),
      ("previousC2X", .native c), ("previousC2Y", .native d),
      ("epoch", .uint u64Max (← number step "epoch")),
      ("$helper8", .bytes 32 (word (17 + ordinal)))] state
  return after

private def mintObserve (state : LedgerState) : Result (List (String × Lean.Json)) := do
  let .uint _ supply ← cellNamed state "totalSupply" | throw "invalid supply"
  let epoch ← match ← accountEntry state "creditEpochs" with
    | none => pure 0
    | some (.scalar (.uint _ value)) => pure value
    | _ => throw "invalid credit epoch"
  let memos ← match ← accountEntry state "memos" with
    | none => pure 0
    | some (.list entries) => pure entries.length
    | _ => throw "invalid memo list"
  return [("supply", decimal supply), ("creditEpoch", decimal epoch), ("memos", decimal memos)]

private def runMint (steps : List Lean.Json) : Result Lean.Json := do
  runSteps (← registered) steps mintCall (fun state _ => mintObserve state)

/-! Curve and hash arithmetic for the token traces -/

private def p : Nat := Field.modulus

/-- Equal to `-(10240 / 10241)`. `Jubjub.pointValid` checks each point on the same curve. -/
private def d : Nat := 0x2a9318e74bfa2b48f5fd9207e6bd7fd4292d7f6d37579d2601065fd6d6343eb1

private structure Extended where
  x : Nat
  y : Nat
  z : Nat
  t : Nat

private def extend (a : Nat × Nat) : Extended := ⟨a.1, a.2, 1, a.1 * a.2 % p⟩

private def sum (a b : Extended) : Extended :=
  let e := (a.x * b.y + a.y * b.x) % p
  let h := (a.y * b.y + a.x * b.x) % p
  let c := d * (a.t * b.t % p) % p
  let z := a.z * b.z % p
  let f := (z + p - c) % p
  let g := (z + c) % p
  ⟨e * f % p, g * h % p, f * g % p, e * h % p⟩

private def power (base exponent : Nat) : Nat := Id.run do
  let mut result := 1
  let mut square := base
  for i in [0:256] do
    if exponent.testBit i then result := result * square % p
    square := square * square % p
  return result

private def affine (a : Extended) : Nat × Nat :=
  let inverse := power a.z (p - 2)
  (a.x * inverse % p, a.y * inverse % p)

private def times (a : Nat × Nat) (n : Nat) : Nat × Nat := Id.run do
  let mut result := extend (0, 1)
  let mut double := extend a
  for i in [0:256] do
    if n.testBit i then result := sum result double
    double := sum double double
  return affine result

private def curve (generator : Nat × Nat) : JubjubOracle where
  pointValid a := if Jubjub.pointValid a.1 a.2 then .ok () else .error "invalid point"
  fromCoordinates x y := if Jubjub.pointValid x y then .ok (x, y) else .error "invalid point"
  mulGenerator n := .ok (times generator n)
  mul a n := .ok (times a n)
  add a b := .ok (affine (sum (extend a) (extend b)))
  neg a := .ok ((p - a.1) % p, a.2)

private def exactContext (hashes : Table) (generator : Nat × Nat) : EvalContext := {
  context hashes with
  jubjub := curve generator
  persistentHash32 := fun input =>
    .ok ((EntryPointHash.sha256Bytes ⟨(input.map UInt8.ofNat).toArray⟩).map UInt8.toNat) }

/-! Impact traces -/

private def natural (raw : Lean.Json) : Result Nat := do
  let some n := (← raw.getStr?).toNat? | throw "invalid number"
  return n

private def inputValue (object : Lean.Json) (input : Input) : Result (String × Value) := do
  let raw ← object.getObjVal? input.name
  let value ← match input.ty with
    | .native => Value.native <$> natural raw
    | .uint maximum => Value.uint maximum <$> natural raw
    | .bool => Value.bool <$> raw.getBool?
    | .bytes size => Value.bytes size <$> raw.getObjValAs? (List Nat) "values"
    | .jubjubPoint => return (input.name, .jubjubPoint (← number raw "x") (← number raw "y"))
    | _ => throw s!"unsupported input type: {input.name}"
  return (input.name, value)

/-- Leave out effects while keeping each guard with its own effect. -/
private def filterEffects (point : Entrypoint) (keep : Effect → _root_.Bool) : Entrypoint :=
  let kept := (point.effects.zipIdx.map fun (effect, i) =>
    (effect, point.effectGuards[i]?.getD none)).filter (keep ·.1)
  {point with effects := kept.map (·.1), effectGuards := kept.map (·.2), effectSpans := []}

private def isClaim : Effect → _root_.Bool
  | .claimContractCall .. => Bool.true
  | _ => Bool.false

private def isCondition : Effect → _root_.Bool
  | .require _ | .requireAbsent .. => Bool.true
  | _ => Bool.false

/-- Every value that the instructions can mention. No condition applies here, so a refused call
still has instructions to compare. -/
private def values (ctx : EvalContext) (point : Entrypoint) (inputs : EvalEnv)
    (before : LedgerState) : Result EvalEnv := do
  let outputs ← point.circuit.outputs.mapM fun item => do
    return (item.name, Value.pack item.ty (← item.value.eval ctx inputs))
  let plain := filterEffects point fun effect => !isClaim effect && !isCondition effect
  let (env, _) ← runEffectsWithGuardsAndEnv ctx plain.effects plain.effectGuards
    (outputs ++ inputs) before
  return env

/-- The plan publishes false for each absence test, so only the ledger can refuse a key that is
present. -/
private def absences (plan : Backend.Impact.Plan) : EvalEnv :=
  (plan.reads.filter (·.name.startsWith "_noctium_absence_")).map fun item =>
    (item.name, .bool Bool.false)

/-- The instructions whose activity condition holds, one group of fields for each. -/
private def activeGroups (ctx : EvalContext) (env : EvalEnv) (plan : Backend.Impact.Plan) :
    Result (List (List Nat)) := do
  let mut groups := []
  for (operation, i) in plan.operations.zipIdx do
    let active ← match plan.activityGuards[i]?.getD none with
      | none => pure Bool.true
      | some condition => condition.eval ctx env
    if active then
      for group in operation.fieldGroups do
        groups := (← group.mapM fun field => do return (← field.eval ctx env) % p) :: groups
  return groups.reverse

private def circuitAccepts (ctx : EvalContext) (point : Entrypoint) (inputs env : EvalEnv)
    (plan : Backend.Impact.Plan) : Result _root_.Bool := do
  let (constrained, _) ← attempt () ((point.circuit.run ctx inputs).map fun _ => ())
  let guards ← plan.guards.mapM (·.eval ctx env)
  return constrained && guards.all id

/-- Run the instructions on the scalar ledger model. The error is the position of the first
instruction that the model refuses. -/
private def execute (operations : List NativeState.Op) (start : NativeState.Machine) :
    Except Nat NativeState.Machine := do
  let mut machine := start
  for (operation, i) in operations.zipIdx do
    let some next := NativeState.step operation machine | throw i
    machine := next
  return machine

private inductive Verdict where
  | accepted
  | refused (by_ : String) (at_ : Option Nat)

/-- The scalar ledger model covers plans over Native, Bool and unsigned integer cells and maps,
without activity conditions. It would run an inactive instruction, so a plan with a condition is
outside it. Outside it the ledger has no Lean verdict, and only the instruction fields are
compared. When the source call succeeded, the model must leave exactly the source's state. -/
private def ledgerVerdict (ctx : EvalContext) (decls : List StateDecl) (env : EvalEnv)
    (plan : Backend.Impact.Plan) (before : LedgerState) (after : Option LedgerState) :
    Result (Option Verdict) := do
  unless plan.activityGuards.all (·.isNone) do return none
  let .ok operations := GenericStateOps.evalPlan ctx env plan | return none
  let some slots := GenericStateEncoding.encodeInitialState decls before | return none
  match execute operations (GenericStateEncoding.initial slots) with
  | .error i => return some (.refused "ledger" i)
  | .ok machine =>
    if let some after := after then
      let some final := GenericStateEncoding.encodeState decls after | throw "unencodable state"
      unless machine.stack == [.vector final] do throw "the ledger model left another state"
    return some .accepted

/-- A plan with a condition gets no verdict, and the same plan without one does. -/
private def verdictGiven (activityGuards : List (Option (Expr .bool))) : _root_.Bool :=
  let plan : Backend.Impact.Plan := {operations := [], reads := [], guards := [], activityGuards}
  match ledgerVerdict (exactContext [] (0, 0)) [] [] plan {} none with
  | .ok verdict => verdict.isSome
  | .error _ => Bool.false

#guard verdictGiven [] && verdictGiven [none] && !verdictGiven [some (.bool Bool.false)]

private def row (name : String) (verdict : Verdict) (modelled : _root_.Bool)
    (groups : Option (List (List Nat))) : Lean.Json :=
  let (refusedBy, at_) := match verdict with
    | .accepted => (Lean.Json.null, none)
    | .refused by_ at_ => (Lean.toJson by_, at_)
  .mkObj [("call", Lean.toJson name), ("accepted", Lean.toJson (refusedBy == .null)),
    ("refusedBy", refusedBy), ("at", Lean.toJson at_), ("ledgerModel", Lean.toJson modelled),
    ("groups", Lean.toJson (groups.map (·.map (·.map toString))))]

/-- Evaluate one call of the compiled plan, and require the source call to agree on acceptance.
A contract claim is left to the caller's transaction, so it takes no part in this verdict. -/
private def traceCall (ctx : EvalContext) (contract : Contract) (name : String)
    (object : Lean.Json) (before : LedgerState) : Result (Lean.Json × LedgerState) := do
  let point := Passes.pruneEntrypoint (← entrypoint contract name)
  let label := s!"{contract.name}.{name}"
  let inputs ← point.circuit.inputs.mapM (inputValue object)
  let plan ← (Backend.Impact.lower contract.state point).mapError (·.message)
  let source := filterEffects point (!isClaim ·)
  let (accepted, after) ← attempt before ((source.run ctx inputs before).map (·.2))
  let overflow := "scalar conversion exceeds unsigned bound"
  let env ← match values ctx point inputs before with
    | .ok env => pure env
    | .error message =>
      if accepted || message != overflow then throw message
      return (row label (.refused "operand" none) Bool.false none, before)
  let env := env ++ absences plan
  let groups ← activeGroups ctx env plan
  let ledger ← ledgerVerdict ctx contract.state env plan before
    (if accepted then some after else none)
  let verdict := if ← circuitAccepts ctx point inputs env plan then ledger.getD .accepted
    else .refused "circuit" none
  unless accepted == (verdict matches .accepted) do throw s!"the plan and source of {label} differ"
  return (row label verdict ledger.isSome groups, after)

private def contractNamed (name : String) : Result Contract := do
  let known := [PrivateClaim, EligibilityRegistry, EscrowVault, OpenZeppelinPort.ConfidentialToken]
  let some found := known.find? (·.name == name) | throw s!"unknown contract: {name}"
  return found

private def initialStates (hashes : Table) (generator : Nat × Nat) (job : Lean.Json) :
    Result (EvalContext × List (String × LedgerState)) := do
  let initial ← job.getObjVal? "initial"
  let ctx := exactContext hashes generator
  match ← text job "operation" with
  | "claim" => return (ctx, [(PrivateClaim.name, ← claimState initial)])
  | "escrow" =>
    let (registry, vault) ← escrowStates initial
    return (ctx, [(EligibilityRegistry.name, registry), (EscrowVault.name, vault)])
  | "mint" =>
    let register ← token "registerWithKey"
    let inputs ← register.circuit.inputs.mapM (inputValue (← job.getObjVal? "registration"))
    let (_, state) ← register.run ctx inputs unregistered
    return (ctx, [(OpenZeppelinPort.ConfidentialToken.name, state)])
  | "token" => return (ctx, [(OpenZeppelinPort.ConfidentialToken.name, unregistered)])
  | name => throw s!"unknown operation: {name}"

/-- The same ledger with a false initialization flag, which some reads refuse. -/
private def uninitialized (state : LedgerState) : LedgerState :=
  {state with cells := state.cells.map fun item =>
    if item.1 == "initialized" then (item.1, .bool Bool.false) else item}

/-- Trace each step's calls from the state it starts in. The states advance only after a step
that the composed run accepted. -/
private def runTrace (hashes : Table) (generator : Nat × Nat) (job : Lean.Json) :
    Result Lean.Json := do
  let (ctx, start) ← initialStates hashes generator job
  let mut states := start
  let mut steps := #[]
  for step in ← items job "steps" do
    let mut next := states
    let mut rows := #[]
    for call in ← items step "calls" do
      let contract ← contractNamed (← text call "contract")
      let some before := states.lookup contract.name | throw "missing contract state"
      let before := if ← step.getObjValAs? _root_.Bool "initialized" then before
        else uninitialized before
      let (row, after) ← traceCall ctx contract (← text call "entrypoint")
        (← call.getObjVal? "inputs") before
      next := next.map fun item => if item.1 == contract.name then (item.1, after) else item
      rows := rows.push row
    if ← step.getObjValAs? _root_.Bool "accepted" then states := next
    steps := steps.push (.arr rows)
  return .arr steps

/-- The entrypoints whose source has no condition that could refuse a call. -/
private def unconditional (contract : Contract) : List String :=
  (contract.entrypoints.filter fun point =>
    point.circuit.constraints.isEmpty && !point.effects.any isCondition).map (·.name)

/-! Driver -/

private def runJob (hashes : Table) (job : Lean.Json) : Result Lean.Json := do
  let steps ← items job "steps"
  let initial ← job.getObjVal? "initial"
  match ← text job "operation" with
  | "claim" => runClaim hashes initial steps
  | "mint" => runMint steps
  | "escrow" => runEscrow hashes initial steps
  | name => throw s!"unknown operation: {name}"

private def inventory : Lean.Json :=
  Lean.Json.mkObj <| [PrivateClaim, EligibilityRegistry, EscrowVault,
    OpenZeppelinPort.ConfidentialToken].map fun contract =>
      (contract.name, Lean.toJson (contract.entrypoints.map (·.name)))

def run (input : Lean.Json) : Result Lean.Json := do
  let hashes ← table input
  let jobs ← items input "jobs"
  match input.getObjVal? "generator" with
  | .error _ => return .mkObj [("entrypoints", inventory),
      ("traces", .arr (← jobs.mapM (runJob hashes)).toArray)]
  | .ok generator =>
    let generator := (← number generator "x", ← number generator "y")
    return .mkObj [("impact", .arr (← jobs.mapM (runTrace hashes generator)).toArray),
      ("unconditional", Lean.toJson (unconditional OpenZeppelinPort.ConfidentialToken))]

end OperationSequences

def main (arguments : List String) : IO Unit := do
  let [path] := arguments | throw (IO.userError "expected a request file")
  let request ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile path))
  IO.println (← IO.ofExcept (OperationSequences.run request)).compress
