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
  fresh : _root_.Bool := Bool.true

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
  return { left := first.snapshot, right := second.snapshot, root := first.address, target := second.address }

private def claimJson (claim : PendingCallClaim) : Json :=
  Json.mkObj [("sequence", toJson claim.sequence), ("address", toJson claim.address),
    ("selector", toJson claim.entryPointHash), ("fields", toJson (claim.commitmentFields.map toString))]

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

private structure Done (contract : Contract) extends Performed contract where
  row : Record

private def Done.refusal (done : Done contract) : Option String :=
  if done.refused then
    some s!"{contract.name}.{done.request.entry.name}: {done.row.refusalMessage.getD "no named rule"}"
  else none

private def attempt (scope : Scope) (before : Snapshot contract) (action : Action contract) :
    Check (Done contract) := do
  if action.guards.any (·.2.2 == callerRefusal) || action.constraints.any (·.2.1 == callerRefusal) then
    throw s!"reserved refusal name '{callerRefusal}', choose another assertion message"
  let (done, row) ← performAt scope before action
  return { toPerformed := done, row }

private def Done.kept (done : Done contract) : Snapshot contract :=
  { done.before with deployment := none, lastCall := none }

private structure Called where
  request : Call
  opening : Nat
  address : List Nat

private def Called.decoded (honest : Called) (claim : PendingCallClaim) : Option Called := do
  let opening :: fields := claim.commitmentFields | none
  let mut rest := fields
  let mut inputs := honest.request.inputs
  for input in honest.request.entry.callArguments do
    let (value, next) ← decodeArgument input.ty rest
    rest := next
    inputs := inputs.map fun (name, old) => (name, if name == input.name then value else old)
  return ⟨{ honest.request with inputs }, opening, claim.address⟩

private inductive Following where
  | same | leftOut (reason : String) | next (called : Called)

private def Called.of (honest : Called) (claims : Array PendingCallClaim) : Following := Id.run do
  let claim :: more := claims.toList | return .same
  unless more.isEmpty do return .leftOut "the parent makes more than one claim"
  unless claim.entryPointHash == EntryPointHash.hash honest.request.entry.name do
    return .leftOut "the claim names another entry"
  if claim.commitmentFields.head? == some 0 then return .leftOut "the claim has the opening 0"
  let some called := honest.decoded claim | return .leftOut "the claim holds no arguments of this entry"
  if called.opening == honest.opening && called.address == honest.address &&
      called.request.inputs == honest.request.inputs then return .same
  return .next called

private def otherTimes (seconds : Nat) : List Nat :=
  ([seconds + 1, seconds - 1, 0, 2 ^ 63].filter fun n => n != seconds && n < 2 ^ 64).eraseDups

private def pairChanges (parent : Done first) (child : Done second) (root target : List Nat)
    (opening : Nat) (session : Hash.Session) : IO (List Json) := do
  let honest : Called := ⟨child.request, opening, target⟩
  let inner := fun (address : List Nat) (ctx : EvalContext) => { ctx with
    ownContractAddress := some address, caller := some (.contract root) }
  let row := fun (left right : Option Json) (called : Called) (seconds : Option Nat) (direct : _root_.Bool) =>
    let sides := (left.toList.map ("left", ·)) ++ (right.toList.map ("right", ·))
    let row := Json.mkObj (sides ++ [("opening", .str (toString called.opening)),
      ("address", toJson called.address), ("direct", toJson direct)])
    seconds.elim row fun n => row.setObjVal! "seconds" (toJson n)
  let withClaim := fun (left : Json) (right : Option Json) (claims : Array PendingCallClaim) (ctx : EvalContext)
      (seconds : Option Nat) => do
    let base := row (some left) right honest seconds Bool.false
    let called ← match honest.of claims with
      | .same => return [base]
      | .leftOut reason => return [base.setObjVal! "leftOut" (.str reason)]
      | .next called => pure called
    let names := called.request.inputs.filterMap fun (name, value) =>
      if child.request.inputs.lookup name == some value then none else some name
    let trial := { called.request.asTrial child.before.ledger with names }
    let (followed, _) ← trial.judge called.request.entry (inner called.address ctx) session
    return [row (some left) (some followed) called seconds Bool.false, base]
  let mut rows := []
  let far := parent.request.inputs.filterMap fun
    | (name, .uint maximum n) =>
      if maximum == 0 || n == maximum - 1 then none
      else
        let inputs := parent.request.inputs.map fun (key, old) =>
          (key, if key == name then Value.uint maximum (maximum - 1) else old)
        some { parent.request.asTrial parent.before.ledger with names := [name], inputs }
    | _ => none
  for trial in far ++ parent.request.trials parent.before.ledger do
    let (left, claims) ← trial.judge parent.request.entry parent.ctx session
    rows := (← withClaim left none claims parent.ctx none) ++ rows
  for trial in child.request.trials child.before.ledger do
    let (right, _) ← trial.judge child.request.entry child.ctx session
    rows := row none (some right) honest none Bool.false :: rows
  for n in [(opening + 1) % Field.modulus, (opening + Field.modulus - 1) % Field.modulus] do
    if n != 0 then rows := row none none { honest with opening := n } none Bool.false :: rows
  for seconds in parent.ctx.blockTimeSeconds.elim [] otherTimes do
    let ctx := { parent.ctx with blockTimeSeconds := some seconds }
    let (left, claims) ← (parent.request.asTrial parent.before.ledger).judge parent.request.entry ctx session
    let (right, _) ← (child.request.asTrial child.before.ledger).judge child.request.entry (inner target ctx) session
    rows := (← withClaim left (some right) claims ctx seconds) ++ rows
  let (right, _) ← (child.request.asTrial child.before.ledger).judge child.request.entry { child.ctx with caller := none } session
  return row none (some right) honest none Bool.true :: rows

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

private def changedRow (row : Record) (session : Hash.Session) : IO (DuplicateChecks × Json) := do
  let (checks, changes) ← row.changes (some []) session
  return (checks, row.replayJson.setObjVal! "changes" (.arr changes.toArray))

private def step (p : PairState parent child) (expected : Option String)
    (a : Option (Done parent)) (b : Option (Done child)) (extra : List (String × Json))
    (changes : Hash.Session → IO (List Json)) : Check (PairState parent child) := do
  let settle := fun {c : Contract} (done : Done c) => if expected.isSome then done.kept else done.after
  let next := { p with
    fresh := Bool.false
    left := a.elim { p.left with lastCall := none } settle
    right := b.elim { p.right with lastCall := none } settle }
  let settled := fun {c : Contract} (after : Snapshot c) => do
    if after.deployment.isSome then return Json.null
    return .arr #[← stateJson after.ledger, ← valuesJson after.wallet.cells]
  let books ← liftM (m := Except String) do return #[← settled next.left, ← settled next.right]
  let row := fun (left right : Option Json) (changes : List (String × Json)) =>
    Json.mkObj ([("pair", .bool Bool.true), ("start", toJson p.fresh),
      ("expected", .str (expected.getD "accepted")), ("addresses", toJson [p.root, p.target]),
      ("claims", .arr ((a.elim #[] (·.claims)).map claimJson)), ("books", .arr books)] ++
      left.toList.map ("left", ·) ++ right.toList.map ("right", ·) ++ extra ++ changes)
  let sampled := fun (_ : Option (List LedgerState)) (session : Hash.Session) => do
    let left ← a.mapM (changedRow ·.row session)
    let right ← b.mapM (changedRow ·.row session)
    let rows ← changes session
    let checks := (left.toList ++ right.toList).flatMap Prod.fst
    return (checks, [row (left.map Prod.snd) (right.map Prod.snd) [("changes", .arr rows.toArray)]])
  let json := row (a.map (·.row.replayJson)) (b.map (·.row.replayJson)) []
  let skippedWrites := if expected.isSome then [] else
    (a.toList.flatMap (·.row.skippedWrites)) ++ (b.toList.flatMap (·.row.skippedWrites))
  modify fun state => { state with calls := state.calls.push { json, changes := sampled, skippedWrites } }
  return next

private def transact (p : PairState parent child) (first : Action parent)
    (second : Option (Leg child)) (expected : Option String) : Check (PairState parent child) := do
  let a ← attempt ⟨p.root, none⟩ p.left first
  let mut b := none
  let mut opening := []
  if !a.refused then
    if let some next := second then
      unless next.opening > 0 && next.opening < context.modulus do throw "invalid child opening"
      opening := [("opening", .str (toString next.opening))]
      b := some (← attempt ⟨p.target, some (.contract p.root)⟩ p.right next.action)
  liftM (checkExpected expected (a.refusal <|> b.bind Done.refusal))
  if expected.isNone && b.isNone then throw "missing accepted child"
  step p expected a b opening fun session => match b, second with
    | some child, some leg => pairChanges a child p.root p.target leg.opening session
    | _, _ => pure []

private def alone (scope : Scope) (before : Snapshot contract) (action : Action contract)
    (expected : Option String) : Check (Done contract) := do
  let done ← attempt scope before action
  unless done.claims.isEmpty do
    throw s!"{contract.name}.{done.request.entry.name} makes a contract call claim, use callPair or refusePair"
  liftM (checkExpected expected done.refusal)
  return done

private def left (p : PairState parent child) (action : Action parent) (expected : Option String) := do
  step p expected (← alone ⟨p.root, none⟩ p.left action expected) none [("alone", .bool Bool.true)] fun _ => pure []

private def right (p : PairState parent child) (action : Action child) (expected : Option String) := do
  step p expected none (← alone ⟨p.target, none⟩ p.right action expected) [("alone", .bool Bool.true)] fun _ => pure []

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
