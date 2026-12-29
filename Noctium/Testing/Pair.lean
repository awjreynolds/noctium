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
  claims : Array PendingCallClaim := #[]
  failure : Option Failure

private def rollback (before : Snapshot contract) : Snapshot contract :=
  { before with deployment := none, lastCall := none }

private def wrongCaller := "wrongCaller"

private def callerSite (request : Call) (ctx : EvalContext) (before : LedgerState) : Option Json := do
  let i ← (request.failureSite ctx before).2
  let rules := (request.entry.effects.take (i + 1)).filter (· matches .requireContractCaller _)
  return Json.mkObj [("field", .str "caller"), ("number", toJson rules.length)]

private def Action.refusal (action : Action contract) (ctx : EvalContext) (before : LedgerState)
    (reason : String) : Option String × Option Json := Id.run do
  let row := fun (kind : Json) (site : Option Json) (message : String) => site.map fun site =>
    Json.mkObj [("kind", kind), ("site", site), ("message", .str message)]
  if reason == "required contract caller mismatch" then
    return (some wrongCaller, row .null (callerSite action.request ctx before) wrongCaller)
  let kind := preparationRefusal reason
  let message := action.message ctx before reason <|> kind
  let early := do row (.str (← kind)) (action.request.refusalSite ctx before (← kind)) (← message)
  return (message, early)

private def visit (before : Snapshot contract) (action : Action contract) (ctx : EvalContext) :
    Except String (Trial contract) := do
  let some op := contract.entrypoints.find? (·.name == action.request.entry.name)
    | throw "unknown pair entry"
  let mut inputs := action.request.inputs
  validateInputs inputs
  for (slot, key) in action.reads do
    let some value := before.wallet.lookup key | throw "missing private state"
    inputs := (slot, value) :: inputs
  if action.guards.any (·.2.2 == wrongCaller) || action.constraints.contains wrongCaller then
    throw s!"reserved refusal name '{wrongCaller}', choose another assertion message"
  let request : Call := ⟨op, inputs⟩
  let action : Action contract := { action with request }
  let mut candidate := rollback before
  let mut failure := none
  let mut early := none
  let mut claims := #[]
  match op.runPendingLedger ctx inputs before.ledger with
  | .error reason =>
    let (message, row) := action.refusal ctx before.ledger reason
    failure := some ⟨request, message, reason⟩
    early := row
  | .ok result =>
    let mut wallet := before.wallet
    for (key, slot) in action.stages do
      let some value := inputs.lookup slot | throw "missing staged value"
      wallet := updateAssoc key value wallet
    candidate := ⟨result.candidate, none, wallet, some (op.name, result.outputs)⟩
    claims := result.claims
  let row := Json.mkObj [("operation", .str op.name), ("inputs", ← valuesJson inputs),
    ("outputs", ← valuesJson ((candidate.lastCall.map Prod.snd).getD [])),
    ("after", ← stateJson candidate.ledger), ("walletAfter", ← valuesJson candidate.wallet),
    ("claims", .arr (claims.map claimJson))]
  return ⟨candidate, early.elim row (row.setObjVal! "refusal"), claims, failure⟩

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
  let far := v.action.request.inputs.filterMap fun
    | (name, .uint maximum n) =>
      if maximum > 0 && n != maximum - 1 then some (v.withInput name (.uint maximum (maximum - 1))) else none
    | _ => none
  let stored := (v.action.reads.map Prod.snd).eraseDups.flatMap fun key =>
    ((v.before.wallet.lookup key).elim [] distinctValues).map fun other =>
      { v with before := { v.before with wallet := updateAssoc key other v.before.wallet } }
  let starts := ((changedStates v.before.ledger).filter (·.2 != v.before.ledger)).map (v.withLedger ·.2)
  let duplicates := (v.action.request.duplicateStates ctx v.before.ledger contract.state).map (v.withLedger ·.2)
  given ++ far ++ stored ++ starts ++ duplicates

private def bytesOfChunks (size : Nat) (chunks : List Nat) : List Nat :=
  let count := (size + 30) / 31
  (List.range size).map fun i => (chunks[count - 1 - i / 31]?.getD 0) / 256 ^ (i % 31) % 256

private def decodeArgument : Ty → List Nat → Option (Value × List Nat)
  | .native, n :: rest => some (.native n, rest)
  | .bool, n :: rest => if n < 2 then some (.bool (n == 1), rest) else none
  | .uint maximum, n :: rest => if n ≤ maximum then some (.uint maximum n, rest) else none
  | .bytes size, fields => do
    let (chunks, rest) := fields.splitAt ((size + 30) / 31)
    let bytes := bytesOfChunks size chunks
    guard ((List.range ((size + 30) / 31)).map (bytesFieldChunk size · bytes) == chunks)
    return (.bytes size bytes, rest)
  | _, _ => none

private structure Called (contract : Contract) where
  variant : Variant contract
  opening : Nat
  address : List Nat

private def Called.of (honest : Called contract) (claims : Array PendingCallClaim) :
    Option (Called contract) := do
  let [claim] := claims.toList | none
  let op ← contract.entrypoints.find? (·.name == honest.variant.action.request.entry.name)
  guard (claim.entryPointHash == EntryPointHash.hash op.name)
  let opening :: fields := claim.commitmentFields | none
  guard (opening != 0)
  let mut rest := fields
  let mut variant := honest.variant
  for input in op.callArguments do
    let (value, next) ← decodeArgument input.ty rest
    rest := next
    variant := variant.withInput input.name value
  return ⟨variant, opening, claim.address⟩

private def Called.differs (called honest : Called contract) : _root_.Bool :=
  called.opening != honest.opening || called.address != honest.address ||
    called.variant.action.request.inputs.any fun (name, value) =>
      honest.variant.action.request.inputs.lookup name != some value

private def Variant.rerun (v : Variant contract) (ctx : EvalContext) :
    Except String (Json × Array PendingCallClaim) := do
  let trial ← visit v.before v.action ctx
  let unjudged := trial.failure.any fun failure =>
    failure.reason.startsWith "unsupported" || failure.reason == "missing execution block time"
  let row := Json.mkObj [("before", ← stateJson v.before.ledger), ("wallet", ← valuesJson v.before.wallet),
    ("visit", trial.visit), ("refused", if unjudged then .null else toJson trial.failure.isSome)]
  return (row, trial.claims)

private structure Contexts where
  root : List Nat
  outer : EvalContext

private def Contexts.inner (c : Contexts) (address : List Nat) : EvalContext :=
  { c.outer with ownContractAddress := some address, caller := some (.contract c.root) }

private def otherTimes (seconds : Nat) : List Nat :=
  ([seconds + 1, seconds - 1, 0, 2 ^ 63].filter fun n => n != seconds && n < 2 ^ 64).eraseDups

private def pairChanges (c : Contexts) (first : Variant parent) (second : Called child) : List Json :=
  let encode := fun (c : Contexts) (x : Variant parent) (y : Called child) => Except.toOption do
    let (left, _) ← x.rerun c.outer
    let (right, _) ← y.variant.rerun (c.inner y.address)
    let row := Json.mkObj [("left", left), ("right", right), ("opening", .str (toString y.opening)),
      ("address", toJson y.address)]
    return c.outer.blockTimeSeconds.elim row fun n => row.setObjVal! "seconds" (toJson n)
  let follow := fun (c : Contexts) (x : Variant parent) => do
    let (_, claims) ← (x.rerun c.outer).toOption
    let called ← second.of claims
    guard (called.differs second)
    encode c x called
  let around := first.around c.outer
  let openings := (distinctValues (.native second.opening)).filterMap fun
    | .native n => if n == 0 then none else some n
    | _ => none
  let own := (second.variant.around (c.inner second.address)).map fun v => { second with variant := v }
  let times := (c.outer.blockTimeSeconds.elim [] otherTimes).map fun n =>
    { c with outer := { c.outer with blockTimeSeconds := some n } }
  let alone := around.map (encode c · second) ++ own.map (encode c first ·) ++
    openings.map fun n => encode c first { second with opening := n }
  let joint := around.map (follow c) ++ times.flatMap fun c => [encode c first second, follow c first]
  let direct := do
    let (right, _) ← (second.variant.rerun { c.inner second.address with caller := none }).toOption
    return Json.mkObj [("right", right), ("opening", .str (toString second.opening)),
      ("address", toJson second.address)]
  (alone ++ [direct]).map (·.getD .null) ++ joint.filterMap id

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
      throw s!"expected refusal: {wanted}, actual: accepted"
  | none, none => return

private def record (p next : PairState parent child) (expected : Option String)
    (a : Option (Trial parent)) (b : Option (Trial child)) (extra : List (String × Json))
    (changes : Unit → List Json) : Check (PairState parent child) := do
  let row := Json.mkObj ([("pair", .bool Bool.true), ("expected", .str (expected.getD "accepted")),
    ("left", ← liftM (book p.root p.left next.left a)),
    ("right", ← liftM (book p.target p.right next.right b))] ++ extra)
  let row := (← get).seconds.elim row fun n => row.setObjVal! "seconds" (toJson n)
  modify fun state => { state with calls := state.calls.push ⟨row, changes, none⟩ }
  return next

private def unchanged (p : PairState parent child) : PairState parent child :=
  { p with left := rollback p.left, right := rollback p.right }

private def PairState.outer (p : PairState parent child) (seconds : Option Nat) : EvalContext :=
  { context with blockTimeSeconds := seconds, ownContractAddress := some p.root }

private def transact (p : PairState parent child) (first : Action parent)
    (second : Option (Leg child)) (expected : Option String) : Check (PairState parent child) := do
  let c : Contexts := ⟨p.root, p.outer (← get).seconds⟩
  let a ← liftM (visit p.left first c.outer)
  let mut actual ← liftM (refusalText c.outer p.left a)
  let mut b := none
  let mut opening := []
  if a.failure.isNone then
    if let some next := second then
      unless next.opening > 0 && next.opening < context.modulus do throw "invalid child opening"
      opening := [("opening", .str (toString next.opening))]
      let trial ← liftM (visit p.right next.action (c.inner p.target))
      actual ← liftM (refusalText (c.inner p.target) p.right trial)
      b := some trial
  liftM (checkExpected expected actual)
  let mut next := unchanged p
  if expected.isNone then
    let some accepted := b | throw "missing accepted child"
    next := { p with left := a.candidate, right := accepted.candidate }
  record p next expected (some a) b opening fun _ => match second with
    | some leg => pairChanges c ⟨p.left, first⟩ ⟨⟨p.right, leg.action⟩, leg.opening, p.target⟩
    | none => []

private def direct (ctx : EvalContext) (before : Snapshot contract) (action : Action contract)
    (expected : Option String) : Check (Trial contract × (Unit → List Json)) := do
  let ctx := { ctx with caller := none }
  let trial ← liftM (visit before action ctx)
  let name := s!"{contract.name}.{action.request.entry.name}"
  unless trial.claims.isEmpty do
    throw s!"{name} makes a contract call claim, use callPair or refusePair"
  liftM (checkExpected expected (← liftM (refusalText ctx before trial)))
  let changes := fun _ => (Variant.around ⟨before, action⟩ ctx).map fun v =>
    ((v.rerun ctx).toOption.map Prod.fst).getD .null
  return (trial, changes)

private def left (p : PairState parent child) (action : Action parent) (expected : Option String) :
    Check (PairState parent child) := do
  let (trial, changes) ← direct (p.outer (← get).seconds) p.left action expected
  let next := if expected.isNone then { unchanged p with left := trial.candidate } else unchanged p
  record p next expected (some trial) none [("alone", .bool Bool.true)] fun u =>
    (changes u).map fun row => Json.mkObj [("left", row), ("opening", .str "1"), ("address", toJson p.target)]

private def right (p : PairState parent child) (action : Action child) (expected : Option String) :
    Check (PairState parent child) := do
  let ctx := { p.outer (← get).seconds with ownContractAddress := some p.target }
  let (trial, changes) ← direct ctx p.right action expected
  let next := if expected.isNone then { unchanged p with right := trial.candidate } else unchanged p
  record p next expected none (some trial) [("alone", .bool Bool.true)] fun u =>
    (changes u).map fun row => Json.mkObj [("right", row), ("opening", .str "1"), ("address", toJson p.target)]

def callPair (p : PairState parent child) (first : Action parent) (second : Leg child) :=
  transact p first (some second) none

def refusePair (p : PairState parent child) (message : String) (first : Action parent)
    (second : Option (Leg child)) := transact p first second (some message)

def callLeft (p : PairState parent child) (action : Action parent) := left p action none

def refuseLeft (p : PairState parent child) (message : String) (action : Action parent) :=
  left p action (some message)

def callRight (p : PairState parent child) (action : Action child) := right p action none

def refuseRight (p : PairState parent child) (message : String) (action : Action child) :=
  right p action (some message)

end Noctium.Testing
