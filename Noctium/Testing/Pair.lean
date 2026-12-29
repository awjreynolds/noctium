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

private structure Failure where
  request : Call
  message : Option String
  reason : String

private structure Trial (contract : Contract) where
  candidate : Snapshot contract
  visit : Json
  failure : Option Failure

private def rollback (before : Snapshot contract) : Snapshot contract :=
  { before with deployment := none, lastCall := none }

private def earlyRefusal (request : Call) (ctx : EvalContext) (before : LedgerState)
    (reason message : String) : Option Json := do
  let kind ← preparationRefusal reason
  let site ← request.refusalSite ctx before kind
  return Json.mkObj [("kind", .str kind), ("site", site), ("message", .str message)]

private def visit (before : Snapshot contract) (action : Action contract) (ctx : EvalContext) :
    Except String (Trial contract) := do
  let some op := contract.entrypoints.find? (·.name == action.request.entry.name)
    | throw "unknown pair entry"
  let mut inputs := action.request.inputs
  validateInputs inputs
  for (slot, key) in action.reads do
    let some value := before.wallet.lookup key | throw "missing private state"
    inputs := (slot, value) :: inputs
  let request : Call := ⟨op, inputs⟩
  let action : Action contract := { action with request }
  let mut candidate := rollback before
  let mut failure := none
  let mut early := none
  let mut claims := #[]
  match op.runPendingLedger ctx inputs before.ledger with
  | .error reason =>
    let message := action.message ctx before.ledger reason <|> preparationRefusal reason
    failure := some ⟨request, message, reason⟩
    early := message.bind (earlyRefusal request ctx before.ledger reason)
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
  return ⟨candidate, early.elim row (row.setObjVal! "refusal"), failure⟩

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
  duplicate : _root_.Bool := Bool.false

private def distinctValues (value : Value) : List Value :=
  ((otherValues value).filter (· != value)).eraseDups

private def Variant.withInputs (v : Variant contract) (inputs : EvalEnv) : Variant contract :=
  { v with action := { v.action with request := { v.action.request with inputs } } }

private def Variant.withInput (v : Variant contract) (name : String) (other : Value) : Variant contract :=
  v.withInputs (updateAssoc name other v.action.request.inputs)

private def Variant.withLedger (v : Variant contract) (ledger : LedgerState) : Variant contract :=
  { v with before := { v.before with ledger } }

private def Variant.around (v : Variant contract) (ctx : EvalContext) : List (Variant contract) :=
  let given := (changedInputs v.action.request.inputs).map fun (_, inputs) => v.withInputs inputs
  let stored := (v.action.reads.map Prod.snd).eraseDups.flatMap fun key =>
    ((v.before.wallet.lookup key).elim [] distinctValues).map fun other =>
      { v with before := { v.before with wallet := updateAssoc key other v.before.wallet } }
  let starts := ((changedStates v.before.ledger).filter (·.2 != v.before.ledger)).map (v.withLedger ·.2)
  let duplicates := (v.action.request.duplicateStates ctx v.before.ledger contract.state).map fun (_, ledger) =>
    { v.withLedger ledger with duplicate := Bool.true }
  given ++ stored ++ starts ++ duplicates

private def Variant.rerun (v : Variant contract) (ctx : EvalContext) : Except String Json := do
  let trial ← visit v.before v.action ctx
  let unjudged := trial.failure.any fun failure =>
    failure.reason.startsWith "unsupported" || failure.reason == "missing execution block time"
  return Json.mkObj [("before", ← stateJson v.before.ledger), ("wallet", ← valuesJson v.before.wallet),
    ("visit", trial.visit), ("duplicate", toJson v.duplicate),
    ("refused", if unjudged then .null else toJson trial.failure.isSome)]

private def pairChanges (p : PairState parent child) (first : Action parent) (second : Leg child)
    (ctx : EvalContext) : List Json :=
  let a : Variant parent := { before := p.left, action := first }
  let b : Variant child := { before := p.right, action := second.action }
  let right := { ctx with ownContractAddress := some p.target, caller := some (.contract p.root) }
  let encode := fun (x : Variant parent) (y : Variant child) (opening : Nat) =>
    match x.rerun ctx, y.rerun right with
    | .ok l, .ok r => Json.mkObj [("left", l), ("right", r), ("opening", .str (toString opening))]
    | _, _ => Json.null
  let openings := (distinctValues (.native second.opening)).filterMap fun
    | .native n => if n == 0 then none else some n
    | _ => none
  let alone := (a.around ctx).map (encode · b second.opening) ++
    (b.around right).map (encode a · second.opening) ++ openings.map (encode a b ·)
  let together := first.request.inputs.flatMap fun (name, value) =>
    let shared := (second.action.request.inputs.filter (·.2 == value)).flatMap fun (peer, _) =>
      (distinctValues value).map fun other =>
        encode (a.withInput name other) (b.withInput peer other) second.opening
    let opened := if value == .native second.opening then
      openings.map fun n => encode (a.withInput name (.native n)) b n else []
    shared ++ opened
  alone ++ together

private def refusalText (ctx : EvalContext) (before : Snapshot contract) (trial : Trial contract) :
    Except String (Option String) := do
  let some { request, message, reason } := trial.failure | return none
  let name := s!"{contract.name}.{request.entry.name}"
  match message with
  | some message => return some s!"{name}: {message}"
  | none =>
    let span := request.failureSpan ctx before.ledger
    throw s!"{name}: {request.privateFailure span reason}\n  at {span.file}:{span.line}:{span.column}"

private def checkExpected (expected actual : Option String) : Except String Unit :=
  match expected, actual with
  | none, some actual => throw s!"unexpected refusal: {actual}"
  | some wanted, some actual =>
    if wanted == actual then return else throw s!"expected refusal: {wanted}, actual: {actual}"
  | some wanted, none => do
    if wanted == "unmatched claim" then
      throw "name the part of the claim that differs, for example \"unmatched claim: arguments\". \
Parts: no call, address, selector, opening, arguments, results"
    unless wanted.startsWith "unmatched claim: " || wanted == "duplicate claim" do
      throw s!"expected refusal: {wanted}, both circuits accepted"
  | none, none => return

private def transact (p : PairState parent child) (first : Action parent)
    (second : Option (Leg child)) (expected : Option String) : Check (PairState parent child) := do
  let seconds := (← get).seconds
  let ctx := { context with blockTimeSeconds := seconds, ownContractAddress := some p.root }
  let inner := { ctx with ownContractAddress := some p.target, caller := some (.contract p.root) }
  let a ← liftM (visit p.left first ctx)
  let mut actual ← liftM (refusalText ctx p.left a)
  let mut b := none
  let mut opening := none
  if a.failure.isNone then
    if let some next := second then
      unless next.opening > 0 && next.opening < context.modulus do throw "invalid child opening"
      opening := some (toString next.opening)
      let trial ← liftM (visit p.right next.action inner)
      actual ← liftM (refusalText inner p.right trial)
      b := some trial
  liftM (checkExpected expected actual)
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
