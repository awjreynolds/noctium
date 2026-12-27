import proofs.SDKScalarImpact
import proofs.SDKCommitRecovery

open Lean Noctium.SDKCommitRecovery Noctium.SDKFinality Noctium.SDKJournal Noctium.SDKPersistence

run_cmd do
  let env ← getEnv
  for root in [``lost_then_retry, ``committed_reload, ``unretained_refused,
      ``changed_batch_refused, ``cache_hit_with_changed_batch, ``unauthorized_refused] do
    unless (env.find? root).any (·.isTheorem) do
      throwError "missing commit recovery theorem {root}"
    for ax in ← Lean.collectAxioms root do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unapproved axiom {ax} in {root}"

/- The control plan comes from the SDK artifact. The host observations,
attempt encodings and initial revisions are synthetic. -/
private def request : Noctium.SDKScalarVerification.Request := ⟨14, 3, 1, 1, 14, 1, 14⟩

private def candidate (base : Nat) : Candidate :=
  let target : Noctium.SDKRecovery.Target := ⟨"attempt", "transaction", "address"⟩
  let reply : Noctium.SDKRecovery.Reply := ⟨target, ⟨9, "block", "state"⟩⟩
  let status : Status := ⟨target, .awaitingCas, reply, true, true, false, false⟩
  { target, journalNamespace := "noctium", session := ⟨0, none, false⟩
    observed := status, committed := {status with
      phase := .committed, privateCommitted := true, privateAcknowledged := true}, recoveryReply := reply
    request := ⟨⟨target.attempt, target.transaction, token base, "digest"⟩, "noctium", true,
      [("cache/last", "14")]⟩
    requestDigest := "digest" }

private def encodeCommit (r : Receipt) : Bytes := [5, r.revision.toUInt8]

private def verify (control : Json) (base : Nat) : Except String Unit := do
  let c := candidate base
  let e : Entry := ⟨4, [4]⟩
  let a := awaiting e c
  let initial : Store := ⟨fun _ => base, fun _ => none, []⟩
  let r : Receipt := ⟨a.identity, base + 1, true⟩
  let first := Noctium.SDKScalarFinality.handoff control request c initial
  unless first.appliedNow && first.reply == some r do
    throw "the emitted ScalarWitness control did not authorize the projected batch"
  let lost := resume a e c initial encodeCommit false false
  let s := lost.store
  unless lost.called && lost.appliedNow && lost.acknowledged.isNone && lost.attempt == a &&
      s.cache a.identity.attempt == some r && s.revision a.space == base + 1 &&
      s.applied == [(a.space, a.writes)] do
    throw "lost CAS reply advanced the attempt or lost a private mutation"
  let premature := resume a e c initial encodeCommit false true
  unless premature.acknowledged.isNone && premature.attempt == a do
    throw "runtime acknowledgement bypassed a missing CAS response"
  let done := committed a r (encodeCommit r)
  let again := {c with observed := c.committed}
  for ack in [true, false] do
    let retry := resume lost.attempt e c s encodeCommit true ack
    unless retry.called && !retry.appliedNow && retry.attempt == done &&
        retry.attempt.stored.revision == 5 && retry.attempt.cas == some r &&
        retry.acknowledged == (if ack then some r else none) &&
        retry.store.revision a.space == base + 1 && retry.store.applied == s.applied do
      throw "cached response failed to persist before runtime acknowledgement"
    let repeated := resume retry.attempt retry.attempt.stored again retry.store encodeCommit true true
    unless !repeated.called && !repeated.appliedNow && repeated.acknowledged == some r &&
        repeated.attempt == done && repeated.store.applied == s.applied do
      throw "Committed replay issued another exchange or changed the record"
  let other : Request :=
    ⟨⟨"next", "another", token (base + 1), "other"⟩, a.space, true, [("cache/last", "3")]⟩
  let delayed := (exchange s other).store
  let late := resume a e c delayed encodeCommit true true
  unless late.called && !late.appliedNow && late.acknowledged == some r &&
      late.attempt == done && late.store.revision a.space == base + 2 &&
      late.store.applied == (other.space, other.writes) :: s.applied do
    throw "intervening writer displaced the original receipt"
  let changed := {c with request := {c.request with writes := []}}
  -- A cache hit by itself does not prove a matching journal body.
  unless (exchange s changed.request).reply == some r do
    throw "unexpected cache-key semantics"
  for bad in [changed, {c with observed := {c.observed with receiptPresent := false}},
      {c with observed := {c.observed with durableAcknowledged := false}},
      {c with observed := {c.observed with phase := .uncertain}}, again,
      {c with request := {c.request with accepted := false}},
      {c with request := {c.request with identity := {a.identity with base := "other"}}},
      {c with
        requestDigest := "other"
        request := {c.request with identity := {a.identity with digest := "other"}}},
      {c with journalNamespace := "other", request := {c.request with space := "other"}}] do
    let refused := resume a e bad s encodeCommit true true
    unless !refused.called && !refused.appliedNow && refused.acknowledged.isNone &&
        refused.attempt == a do
      throw "recovery admitted changed contents or unverified finality"
  for current in [{e with bytes := [9]}, {e with revision := 5}] do
    let refused := resume a current c s encodeCommit true true
    unless !refused.called && refused.acknowledged.isNone && refused.attempt == a do
      throw "recovery skipped the current attempt check"
  for forged in [{r with identity := {a.identity with transaction := "other"}},
      {r with revision := r.revision + 1}, {r with committed := false}] do
    let refused := finishCommit a ⟨s, some forged, false⟩ encodeCommit true
    unless refused.acknowledged.isNone && refused.attempt == a do
      throw "recovery persisted a mismatching receipt"
  let absent := {s with cache := fun _ => none}
  let missing := resume done done.stored again absent encodeCommit true true
  unless !missing.called && missing.acknowledged.isNone && missing.attempt == done do
    throw "Committed replay accepted a missing private receipt"
  for revision in [0, maxRevision + 1] do
    let invalid := {a with stored := {e with revision}}
    let denied := resume invalid invalid.stored c s encodeCommit true true
    unless !denied.called && denied.acknowledged.isNone && denied.attempt == invalid do
      throw "recovery accepted an invalid stored attempt revision"
  let full := {a with stored := {e with revision := maxRevision}}
  let exhausted := resume full full.stored c s encodeCommit true true
  unless exhausted.called && !exhausted.appliedNow && exhausted.acknowledged.isNone &&
      exhausted.attempt == full && exhausted.store.cache a.identity.attempt == some r do
    throw "exhausted attempt revision advanced or lost the retained receipt"
  let identical := resume a e c s (fun _ => e.bytes) true true
  unless identical.acknowledged.isNone && identical.attempt == a do
    throw "unchanged Accepted bytes acknowledged as Committed"

def main (args : List String) : IO Unit := do
  let [dir] := args | throw (IO.userError "expected SDK artifact directory")
  let planPath := System.FilePath.mk dir / "TypedWitness.ScalarWitness.claim.impact.json"
  let rawPlan ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile planPath))
  unless Noctium.SDKScalarImpact.matchesPlan rawPlan do
    throw (IO.userError "unexpected ScalarWitness plan")
  let text ← IO.FS.readFile (System.FilePath.mk dir /
    "TypedWitness.ScalarWitness.claim.witness.control.json")
  let control ← IO.ofExcept (Json.parse text)
  for base in [0, 1] do IO.ofExcept (verify control base)
  IO.println "Commit recovery checked 6 theorems, r0 and r1 reply loss, delayed retry and Committed reload."
