import proofs.SDKScalarImpact
import proofs.SDKScalarFinality

open Lean Noctium.SDKScalarFinality

run_cmd do
  let env ← getEnv
  for root in [``frozen_iff, ``waiting_refused, ``failure_refused, ``changed_batch_refused,
      ``unauthorized_refused, ``applied_iff, ``stale_base_conflict, ``native_commit_once] do
    unless (env.find? root).any (·.isTheorem) do
      throwError "missing ScalarWitness handoff theorem {root}"
    for ax in ← Lean.collectAxioms root do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unapproved axiom {ax} in {root}"

/- Exercise the Lean transition with the emitted control plan and synthetic
host evidence. No wallet, ledger or private journal is loaded here. -/

private def request : Noctium.SDKScalarVerification.Request := ⟨14, 3, 1, 1, 14, 1, 14⟩
private def batch : Batch := [("cache/last", "14")]

private def candidate : Noctium.SDKFinality.Candidate :=
  let target : Noctium.SDKRecovery.Target := ⟨"attempt", "transaction", "address"⟩
  let reply : Noctium.SDKRecovery.Reply := ⟨target, ⟨9, "block", "state"⟩⟩
  let status : Noctium.SDKFinality.Status := ⟨target, .awaitingCas, reply, true, true, false, false⟩
  { target, journalNamespace := "noctium", session := ⟨0, none, false⟩
    observed := status, committed := status, recoveryReply := reply
    request := ⟨⟨target.attempt, target.transaction, "r0", "digest"⟩, "noctium", true, batch⟩
    requestDigest := "digest" }

private def store (rev : Nat) : Noctium.SDKJournal.Store :=
  ⟨fun _ => rev, fun _ => none, []⟩

private def verify (control : Json) : Except String Unit := do
  let c := candidate
  let step := handoff control request c (store 0)
  let lost := Noctium.SDKFinality.dropAcknowledgement step
  let retry := handoff control request c lost.store
  unless step.appliedNow && lost.reply.isNone && !retry.appliedNow &&
      retry.reply == some ⟨c.request.identity, 1, true⟩ &&
      retry.store.revision c.request.space == 1 &&
      retry.store.applied == [(c.request.space, batch)] do
    throw "ScalarWitness handoff or retry disagreed"
  let stale := handoff control request c (store 1)
  let conflict := handoff control request c stale.store
  unless !stale.appliedNow && !conflict.appliedNow &&
      stale.reply == some ⟨c.request.identity, 1, false⟩ && conflict.reply == stale.reply &&
      conflict.store.revision c.request.space == 1 && conflict.store.applied.isEmpty do
    throw "ScalarWitness conflict changed a private write"
  let refused := fun (step : Noctium.SDKJournal.Step) =>
    !step.appliedNow && step.reply.isNone && step.store.applied.isEmpty &&
      step.store.revision c.request.space == 0 && (step.store.cache c.target.attempt).isNone
  let withWrites := fun (writes : Batch) => {c with request := {c.request with writes}}
  for changed in [withWrites [("cache/other", "14")], withWrites [("cache/last", "1")],
      withWrites (batch ++ batch), {c with requestDigest := "other"},
      {c with journalNamespace := "other"}, {c with observed := {c.observed with phase := .submitted}},
      {c with request := {c.request with accepted := false}}] do
    unless refused (handoff control request changed (store 0)) do
      throw "ScalarWitness accepted an altered batch or unverified finality"
  -- The pending invocation retains 1 in its overlay. The failed invocation
  -- drops the overlay. Neither matching payload authorizes a store request.
  let pending := {request with secondRead := 0}
  let failed := {request with secondLookup := 0}
  unless refused (handoff control pending (withWrites [("cache/last", "1")]) (store 0)) &&
      refused (handoff control failed (withWrites []) (store 0)) &&
      refused (handoff control pending c (store 0)) &&
      refused (handoff control failed c (store 0)) &&
      refused (handoff Json.null request c (store 0)) do
    throw "ScalarWitness accepted an incomplete invocation"

def main (args : List String) : IO Unit := do
  let [dir] := args | throw (IO.userError "expected SDK artifact directory")
  let planPath := System.FilePath.mk dir / "TypedWitness.ScalarWitness.claim.impact.json"
  let rawPlan ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile planPath))
  unless Noctium.SDKScalarImpact.matchesPlan rawPlan do
    throw (IO.userError "unexpected ScalarWitness plan")
  let text ← IO.FS.readFile (System.FilePath.mk dir /
    "TypedWitness.ScalarWitness.claim.witness.control.json")
  IO.ofExcept (verify (← IO.ofExcept (Json.parse text)))
  IO.println "ScalarWitness handoff checked 8 theorems, lost acknowledgement, stale conflict and 12 refusals."
