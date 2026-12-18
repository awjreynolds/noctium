import proofs.SDKDelayedAcceptance

open Lean Noctium.SDKDelayedAcceptance Noctium.SDKCommitRecovery Noctium.SDKCompetingAttempts Noctium.SDKFinality
open Noctium.SDKJournal Noctium.SDKPersistence

run_cmd do
  let env ← getEnv
  for root in [``handoff_iff, ``delayed, ``terminal_absorbs, ``refreshed, ``restored_conflict] do
    unless (env.find? root).any (·.isTheorem) do
      throwError "missing delayed acceptance theorem {root}"
    for ax in ← Lean.collectAxioms root do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unapproved axiom {ax} in {root}"

private def candidate (base : Nat) (name : String) : Candidate :=
  let target : Noctium.SDKRecovery.Target := ⟨"attempt-" ++ name, "tx-" ++ name, "contract"⟩
  let reply : Noctium.SDKRecovery.Reply := ⟨target, 7, "block", "state-" ++ name⟩
  let status : Status := ⟨target, .awaitingCas, reply, true, true, false, false⟩
  let digest := "digest-" ++ name
  { target, journalNamespace := "noctium", session := ⟨0, none, false⟩
    observed := status, committed := {status with
      phase := .committed, privateCommitted := true, privateAcknowledged := true}, recoveryReply := reply
    request := ⟨⟨target.attempt, target.transaction, token base, digest⟩, "noctium", true,
      [("cache/last", name)]⟩
    requestDigest := digest }

/- Distinct, synthetic bytes stand in for authenticated attempt encodings. -/
private def encode (r : Receipt) : Bytes := (reprStr r).toUTF8.data.toList

private def verify (n base : Nat) : Except String Unit := do
  let c := candidate base "14"
  let s : Store := ⟨fun _ => base + 1, fun _ => none, [("noctium", [("cache/last", "other")])]⟩
  let start : Slot := ⟨.submitted, n, [2]⟩
  let accepted : Bytes := [4]
  let lost := persist true (some start.stored) (some n) [3]
  let old := install start .uncertain lost
  let late := accept old n accepted
  unless accept start n accepted == .written ⟨n + 1, accepted⟩ &&
      old == ⟨.uncertain, n + 1, [3]⟩ && allowsAcceptance old.phase &&
      persist true (some old.stored) (some n) [3] == .retained (n + 1) &&
      late == .refused && install old .awaitingCas late == old &&
      (handoff late old accepted c s).isNone do
    throw "stale Accepted write passed the revision check, blocked an exact retry or reached CAS"

  let first := accept old (n + 1) accepted
  let now := install old .awaitingCas first
  let other := accept now (n + 1) accepted
  unless now == ⟨.awaitingCas, n + 2, accepted⟩ && other == .retained (n + 2) &&
      accept now (n + 2) accepted == other &&
      accept now (n + 1) [8] == .refused && accept now n accepted == .refused do
    throw "Accepted retries lost byte or revision identity"
  let current := {s with revision := fun _ => base, applied := []}
  let some applied := handoff other now accepted c current
    | throw "current private base did not admit a retry"
  unless applied.appliedNow && applied.store.applied == [(c.request.space, c.request.writes)] &&
      (handoff first now accepted {c with requestDigest := "other"} current).isNone do
    throw "private exchange missed its positive or identity control"

  let some step := handoff first now accepted c s
    | throw "fresh attempt revision did not reach CAS"
  let r : Receipt := ⟨c.request.identity, base + 1, false⟩
  let a := awaiting now.stored c
  let last := terminal a step.store .conflicted r encode
  let final := install now .conflicted last
  unless step.reply == some r && !step.appliedNow &&
      step.store.cache r.identity.attempt == some r && step.store.revision a.space == base + 1 &&
      step.store.applied == s.applied && final == ⟨.conflicted, n + 3, encode r⟩ do
    throw "private conflict changed a batch, lost its receipt or advanced the wrong attempt revision"

  let attempts := [(n, accepted), (n + 1, accepted), (n + 2, accepted), (n + 3, accepted)]
  unless arrivals final attempts == final && !allowsAcceptance final.phase &&
      accept final (n + 3) accepted == .refused &&
      persist true (some final.stored) (some (n + 3)) (encode r) == .retained (n + 3) &&
      (handoff other final accepted c step.store).isNone &&
      reload {a with stored := final.stored, cas := some r} .conflicted step.store
        (some c.observed.receipt) == some r do
    throw "terminal conflict reopened after a late write or a second pre-CAS barrier"

def main : IO Unit := do
  -- Submitted@2 in both hosts. The second schedule ends at UInt64.max.
  for n in [2, maxRevision - 3] do
    for base in [0, 1] do IO.ofExcept (verify n base)
  IO.println "Delayed acceptance checked 5 theorems, stale and exact retries, fresh conflict and terminal refusal."
