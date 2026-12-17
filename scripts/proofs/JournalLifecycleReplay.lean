import proofs.JournalLifecycle

/-! A finite comparison with runtime/src/lifecycle.rs. The host has already
checked the binding attempt and frozen one journal. Rust receives no digest
argument on execution success. Only the original digest is replayed here. -/
namespace Noctium.Witness.JournalLifecycle.Replay

abbrev Command := String × Event

def success : Command := ("success", .executionSucceeded fixtureDigest)
def failure : Command := ("failure", .executionFailed)
def cancel : Command := ("cancel", .cancel)
def bindTx : Command := ("bind", .bind fixtureTransaction fixtureAttempt)

def notices : List (String × (String → String → Event)) :=
  [("persist", .persisted), ("submit", .submitted), ("uncertain", .uncertain),
   ("accept", .accepted), ("partial", .partiallyAccepted), ("reject", .rejected)]

def probes : List Command :=
  let tx := fixtureTransaction
  let id := fixtureAttempt
  let otherTx := String.ofList (List.replicate 64 'd')
  let otherId := String.ofList (List.replicate 64 'e')
  let outcomes : List (String × (String → String → String → String → Event)) :=
    [("commit", .casCommitted), ("conflict", .casConflict)]
  [success, failure, cancel, bindTx, ("bind+tx", .bind otherTx id)] ++
    notices.flatMap (fun (key, event) =>
      [(key, event tx id), (key ++ "+tx", event otherTx id), (key ++ "+attempt", event tx otherId)]) ++
    outcomes.flatMap (fun (key, event) =>
      [(key, event tx id "r0" "r1"), (key ++ "+tx", event otherTx id "r0" "r1"),
       (key ++ "+attempt", event tx otherId "r0" "r1"), (key ++ "+base", event tx id "r2" "r1"),
       (key ++ "+same", event tx id "r0" "r0"), (key ++ "+other", event tx id "r0" "r2"),
       (key ++ "+bad", event tx id "r0" "bad value")])

/-- Prefixes distinguish unbound, bound and persisted preparation, both
submission outcomes, terminal receipts and cancellation with retained flags. -/
def histories : List (List String) :=
  let prepared := ["success"]
  let bound := prepared ++ ["bind"]
  let persisted := bound ++ ["persist"]
  let submitted := persisted ++ ["submit"]
  let uncertain := submitted ++ ["uncertain"]
  [[], ["failure"], prepared, bound, persisted] ++
    [[], prepared, bound, persisted].map (· ++ ["cancel"]) ++
    [submitted, uncertain].flatMap (fun trace =>
      [trace, trace ++ ["reject"], trace ++ ["partial"], trace ++ ["accept"],
       trace ++ ["accept", "commit"], trace ++ ["accept", "conflict"]])

def phaseName : Phase → String
  | .open => "Open"
  | .prepared => "Prepared"
  | .submitted => "Submitted"
  | .uncertain => "Uncertain"
  | .awaitingCas => "AwaitingCas"
  | .partiallyAccepted => "PartiallyAccepted"
  | .committed => "Committed"
  | .rejected => "Rejected"
  | .cancelled => "Cancelled"
  | .failed => "Failed"
  | .conflicted => "Conflicted"

def effectName : Effect → String
  | .none => "None"
  | .requestCas => "RequestCas"
  | .dropJournal => "DropJournal"

def emit : IO Unit := do
  for history in histories do
    let events ← history.mapM fun name => do
      let some (_, e) := probes.find? (·.1 == name) | throw (IO.userError "unknown command")
      pure e
    let some (state, _) := runFrom fixtureContext (.stage "claims/used" "1" :: events)
      | throw (IO.userError "invalid lifecycle prefix")
    for (name, event) in probes do
      let (next, effect) := match apply state event with
        | none => (state, "Invalid")
        | some step => (step.state, effectName step.effect)
      let path := if history.isEmpty then "-" else String.intercalate "," history
      IO.println (String.intercalate " " [path, name, effect, phaseName next.phase,
        toString next.transactionId.isSome, toString next.persisted, toString next.accepted])

end Noctium.Witness.JournalLifecycle.Replay

def main : IO Unit := Noctium.Witness.JournalLifecycle.Replay.emit
