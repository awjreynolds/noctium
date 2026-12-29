import Noctium.Testing

namespace Noctium.Testing
open Lean (Json toJson)

structure Addressed (contract : Contract) where
  address : List Nat
  snapshot : Snapshot contract

structure PairState (parent child : Contract) where
  left : Snapshot parent
  right : Snapshot child
  root : List Nat
  target : List Nat

structure Leg (contract : Contract) where
  opening : Nat
  action : Action contract

def leg (opening : Nat) (action : Action contract) : Leg contract := ⟨opening, action⟩

def missing : Option (Leg contract) := none

def atAddress (address : List Nat) (deploy : Check (Snapshot contract)) :
    Check (Addressed contract) := do
  unless canonical context (.bytes 32) address && address.any (· != 0) do
    throw "expected a nonzero Bytes32 address"
  let snapshot ← deploy
  unless snapshot.deployment.isSome do throw "expected a fresh deployment"
  return ⟨address, snapshot⟩

def pair (first : Addressed parent) (second : Addressed child) : Check (PairState parent child) := do
  if first.address == second.address then throw "pair addresses must differ"
  return ⟨first.snapshot, second.snapshot, first.address, second.address⟩

private def claimJson (claim : PendingCallClaim) : Json :=
  Json.mkObj [("sequence", toJson claim.sequence), ("address", toJson claim.address),
    ("selector", toJson claim.entryPointHash), ("fields", toJson (claim.commitmentFields.map toString))]

private structure Trial (contract : Contract) where
  candidate : Snapshot contract
  visit : Json
  failure : Option String

private def rollback (before : Snapshot contract) : Snapshot contract :=
  { before with deployment := none, lastCall := none }

private def visit (before : Snapshot contract) (action : Action contract) (ctx : EvalContext) :
    Except String (Trial contract) := do
  let some op := contract.entrypoints.find? (·.name == action.request.entry.name)
    | throw "unknown pair entry"
  let mut inputs := action.request.inputs
  validateInputs inputs
  for (slot, key) in action.reads do
    let some value := before.wallet.lookup key | throw "missing private state"
    inputs := (slot, value) :: inputs
  let action : Action contract := { action with request := ⟨op, inputs⟩ }
  let mut candidate := rollback before
  let mut failure := none
  let mut claims := #[]
  match op.runPendingLedger ctx inputs before.ledger with
  | .error reason =>
    let some message := action.message ctx before.ledger reason | throw "pair evaluation failed"
    failure := some s!"{contract.name}.{op.name}: {message}"
  | .ok result =>
    let mut wallet := before.wallet
    for (key, slot) in action.stages do
      let some value := inputs.lookup slot | throw "missing staged value"
      wallet := updateAssoc key value wallet
    candidate := ⟨result.candidate, none, wallet, some (op.name, result.outputs)⟩
    claims := result.claims.map claimJson
  let row := Json.mkObj [("operation", .str op.name), ("inputs", ← valuesJson inputs),
    ("outputs", ← valuesJson ((candidate.lastCall.map Prod.snd).getD [])),
    ("after", ← stateJson candidate.ledger), ("walletAfter", ← valuesJson candidate.wallet),
    ("claims", .arr claims)]
  return ⟨candidate, row, failure⟩

private def book (address : List Nat) (before committed : Snapshot contract)
    (trial : Option (Trial contract)) : Except String Json := do
  let mut row := Json.mkObj [("contract", .str contract.name), ("address", toJson address),
    ("before", ← stateJson before.ledger), ("wallet", ← valuesJson before.wallet),
    ("committed", ← stateJson committed.ledger), ("walletCommitted", ← valuesJson committed.wallet)]
  if let some args := before.deployment then row := row.setObjVal! "constructor" (← valuesJson args)
  if let some t := trial then row := row.setObjVal! "visit" t.visit
  return row

private structure Variant (contract : Contract) where
  before : Snapshot contract
  action : Action contract

private def variants (v : Variant contract) : List (Variant contract) :=
  let inputs := v.action.request.inputs
  let changed := inputs.flatMap fun (name, value) =>
    ((otherValues value).filter (· != value)).eraseDups.map fun other =>
      let request := { v.action.request with inputs := updateAssoc name other inputs }
      { v with action := { v.action with request } }
  changed ++ ((changedStates v.before.ledger).filter (·.2 != v.before.ledger)).map fun (_, ledger) =>
    { v with before := { v.before with ledger } }

private def rerun (v : Variant contract) (ctx : EvalContext) : Except String Json := do
  let .ok t := visit v.before v.action ctx | do
    let inputs ← valuesJson v.action.request.inputs
    let before ← stateJson v.before.ledger
    let row := Json.mkObj [("operation", .str v.action.request.entry.name), ("inputs", inputs),
      ("outputs", .mkObj []), ("after", before), ("walletAfter", ← valuesJson v.before.wallet),
      ("claims", .arr #[])]
    return Json.mkObj [("before", before), ("visit", row), ("refused", .null)]
  return Json.mkObj [("before", ← stateJson v.before.ledger), ("visit", t.visit),
    ("refused", toJson t.failure.isSome)]

private def replaceInput (v : Variant c) (name : String) (other : Value) : Variant c :=
  let request := { v.action.request with inputs := updateAssoc name other v.action.request.inputs }
  { v with action := { v.action with request } }

private def pairChanges (p : PairState parent child) (first : Action parent) (second : Leg child)
    (ctx : EvalContext) : List Json := Id.run do
  let a : Variant parent := ⟨p.left, first⟩
  let b : Variant child := ⟨p.right, second.action⟩
  let right := { ctx with ownContractAddress := some p.target, caller := some (.contract p.root) }
  let encode := fun x y =>
    match rerun x ctx, rerun y right with
    | .ok l, .ok r => Json.mkObj [("left", l), ("right", r)]
    | _, _ => Json.null
  let xs := variants a
  let ys := variants b
  let mut rows := (xs.map (encode · b)) ++ (ys.map (encode a ·))
  for (name, value) in first.request.inputs do
    if second.action.request.inputs.lookup name != some value then continue
    for other in ((otherValues value).filter (· != value)).eraseDups do
      rows := encode (replaceInput a name other) (replaceInput b name other) :: rows
  return rows

private def transact (p : PairState parent child) (first : Action parent)
    (second : Option (Leg child)) (expected : Option String) : Check (PairState parent child) := do
  let seconds := (← get).seconds
  let ctx := { context with blockTimeSeconds := seconds, ownContractAddress := some p.root }
  let a ← liftM (visit p.left first ctx)
  let mut b := none
  let mut opening := none
  if a.failure.isNone then
    if let some next := second then
      unless next.opening > 0 && next.opening < context.modulus do throw "invalid child opening"
      opening := some (toString next.opening)
      b := some (← liftM (visit p.right next.action
        { ctx with ownContractAddress := some p.target, caller := some (.contract p.root) }))
  let failure := a.failure <|> (b.bind Trial.failure)
  if let some actual := failure then
    unless expected == some actual do throw s!"unexpected refusal: {actual}"
  else if let some wanted := expected then
    unless wanted == "unmatched claim" || wanted == "duplicate claim" do
      throw s!"expected refusal: {wanted}, both circuits accepted"
  let mut left := rollback p.left
  let mut right := rollback p.right
  if expected.isNone then
    let some accepted := b | throw "missing accepted child"
    left := a.candidate
    right := accepted.candidate
  let record := Json.mkObj [("pair", .bool Bool.true), ("expected", .str (expected.getD "accepted")),
    ("left", ← liftM (book p.root p.left left (some a))),
    ("right", ← liftM (book p.target p.right right b))]
  let record := seconds.elim record fun n => record.setObjVal! "seconds" (toJson n)
  let record := opening.elim record fun n => record.setObjVal! "opening" (.str n)
  let changes := fun (_ : Unit) => match second with
    | some next => pairChanges p first next ctx
    | none => []
  modify fun state => { state with calls := state.calls.push ⟨record, changes, none⟩ }
  return { p with left, right }

def callPair (p : PairState parent child) (first : Action parent) (second : Leg child) :=
  transact p first (some second) none

def refusePair (p : PairState parent child) (message : String) (first : Action parent)
    (second : Option (Leg child)) := transact p first second (some message)

end Noctium.Testing
