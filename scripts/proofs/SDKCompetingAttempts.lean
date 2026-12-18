import proofs.SDKRetryObserver

open Noctium.SDKRetryObserver

open Lean Noctium.SDKCommitRecovery Noctium.SDKCompetingAttempts Noctium.SDKFinality
open Noctium.SDKJournal Noctium.SDKPersistence

run_cmd do
  let env ← getEnv
  for root in [``both_lost, ``replay_both_orders, ``terminal_iff, ``reload_iff,
      ``exact_trace, ``after_writes, ``Noctium.SDKRetryObserver.two_run] do
    unless (env.find? root).any (·.isTheorem) do
      throwError "missing competing-attempt theorem {root}"
    for ax in ← Lean.collectAxioms root do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unapproved axiom {ax} in {root}"

private def candidate (base : Nat) (name : String) : Candidate :=
  let target : Noctium.SDKRecovery.Target := ⟨"attempt-" ++ name, "tx-" ++ name, "contract"⟩
  let reply : Noctium.SDKRecovery.Reply := ⟨target, 7, "block", "state-" ++ name⟩
  let status : Status := ⟨target, .awaitingCas, reply, true, true, false, false⟩
  let digest := "digest-" ++ name
  { target, journalNamespace := "vault", session := ⟨0, none, false⟩
    observed := status, committed := {status with
      phase := .committed, privateCommitted := true, privateAcknowledged := true}, recoveryReply := reply
    request := ⟨⟨target.attempt, target.transaction, token base, digest⟩, "vault", true,
      [("shared", name)]⟩
    requestDigest := digest }

/- Distinct, synthetic bytes stand in for authenticated attempt encodings. -/
private def encode (r : Receipt) : Bytes := (reprStr r).toUTF8.data.toList

private def verify (base : Nat) (first second : String) : Except String Unit := do
  let c := candidate base first
  let d := candidate base second
  let a := awaiting ⟨4, first.toUTF8.data.toList⟩ c
  let b := awaiting ⟨4, second.toUTF8.data.toList⟩ d
  let initial : Store := ⟨fun _ => base, fun _ => none, []⟩
  let win : Receipt := ⟨a.identity, base + 1, true⟩
  let conflict : Receipt := ⟨b.identity, base + 1, false⟩
  let x := lose a c initial
  let y := lose b d x.store
  let s := y.store
  unless x.called && x.appliedNow && x.acknowledged.isNone && x.attempt == a &&
      y.called && !y.appliedNow && y.acknowledged.isNone && y.attempt == b &&
      s.cache a.identity.attempt == some win && s.cache b.identity.attempt == some conflict &&
      s.applied == [(a.space, a.writes)] && s.revision a.space == base + 1 &&
      s.revision "unrelated" == base do
    throw "lost replies changed an Accepted entry or failed to retain the sole winning write"
  let other := candidate (base + 1) "later"
  let delayed := (exchange s other.request).store
  unless delayed.revision a.space == base + 2 &&
      delayed.applied == (a.space, other.request.writes) :: s.applied do
    throw "intervening writer did not apply"
  for t in [s, delayed] do
    let crossed := {c with request := {c.request with writes := []}}
    let schedule : List Probe := [
      ⟨false, b.stored, d⟩, ⟨true, a.stored, c⟩, ⟨true, a.stored, crossed⟩,
      ⟨false, {b.stored with revision := 5}, d⟩, ⟨true, a.stored, d⟩,
      ⟨true, a.stored, c⟩, ⟨false, b.stored, d⟩]
    let (last, trace) := Noctium.SDKRetryObserver.observe a b t schedule
    unless trace == [some false, some true, none, none, none, some true, some false] &&
        last.applied == t.applied && last.revision a.space == t.revision a.space &&
        last.cache a.identity.attempt == some win && last.cache b.identity.attempt == some conflict do
      throw "mixed retries changed the store or disclosed the wrong outcome"
    let (p, q) := replay x.attempt y.attempt c d t
    let (u, v) := replay y.attempt x.attempt d c q.store
    for (step, expected) in [(p, win), (q, conflict), (u, conflict), (v, win)] do
      unless step.reply == some expected && !step.appliedNow && step.store.applied == t.applied &&
          step.store.revision a.space == t.revision a.space &&
          step.store.cache a.identity.attempt == some win &&
          step.store.cache b.identity.attempt == some conflict do
        throw "restart changed a cached outcome or repeated a mutation"
    let mut terminals := []
    for (attempt, own, crossed, source) in [(a, win, conflict, c), (b, conflict, win, d)] do
      let phase := phaseOf own
      unless terminal attempt t (phaseOf crossed) own encode == .refused do
        throw "terminal phase contradicted the retained receipt"
      for bad in [crossed, {own with committed := !own.committed},
          {own with revision := own.revision + 1},
          {own with identity := {own.identity with digest := crossed.identity.digest}}] do
        unless terminal attempt t phase bad encode == .refused do
          throw "terminal persistence accepted a crossed or forged receipt"
      let .written entry := terminal attempt t phase own encode
        | throw "terminal persistence failed for the retained outcome"
      unless entry == ⟨5, encode own⟩ do throw "terminal revision or bytes changed"
      let saved := {attempt with stored := entry, cas := some own}
      terminals := (saved, own, source.observed.receipt) :: terminals
      let changed := {source with request := {source.request with writes := []}}
      unless (exchange t changed.request).reply == some own do
        throw "the changed batch control missed the cache"
      for denied in [changed, {source with observed := {source.observed with receiptPresent := false}},
          {source with observed := {source.observed with phase := .uncertain}}] do
        unless (retry attempt attempt.stored denied t).reply.isNone do
          throw "restart admitted changed writes or missing authorization"
      unless (retry attempt {attempt.stored with revision := 5} source t).reply.isNone do
        throw "restart admitted a stale Accepted entry"

    -- Terminal attempts reopen in the opposite order, with no new private CAS.
    for (saved, own, observation) in terminals do
      let phase := phaseOf own
      let otherPhase := if own.committed then TerminalPhase.conflicted else .committed
      let missing := {t with cache := fun _ => none}
      unless (reload saved phase t none).isNone &&
          (reload saved phase t (some other.observed.receipt)).isNone &&
          (reload saved otherPhase t (some observation)).isNone &&
          (reload saved phase missing (some observation)).isNone &&
          reload saved phase t (some observation) == some own do
        throw "terminal reload lost the outcome or skipped revalidation"

def main : IO Unit := do
  for base in [0, 1, maxRevision - 2] do
    IO.ofExcept (verify base "one" "two")
    IO.ofExcept (verify base "two" "one")
  IO.println "Competing attempts checked 7 theorems, both winners, lost replies, mixed retries and terminal reload."
