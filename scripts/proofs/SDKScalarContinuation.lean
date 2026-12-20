import proofs.SDKScalarContinuation

open Lean Noctium Noctium.Verification
open Noctium.SDKScalarContinuation Noctium.SDKFinality Noctium.SDKScalarFinality
open Noctium.SDKJournal (Store Step Receipt token)

open Noctium.SDKScalarVerification (Request SourceOutcome embed)
open Noctium.SDKScalarImpact (Accepted Matches context successor)

/- Pin both source and native conclusions independently of Execution. Shared
namespace and projected batches do not establish a shared contract address
or link a receipt to a specific execution. The host supplies both bindings. -/
private def expectedExecution (plan call : Json) (hash : NativeRelation.Hash)
    (old value : Fin 256) (r : Request) : Prop :=
  SourceOutcome context r old ∧
  Accepted plan call hash (embed r.expected) (embed old) (embed value) (embed value)
    r.privateFields (successor (embed value))

private def expectedContinuation : Prop :=
  ∀ (control plan call : Json), SDKScalarControl.checked control = Bool.true →
    Matches plan → SDKScalarRelation.checked call = Bool.true →
  ∀ (hash : NativeRelation.Hash) (old x y : Fin 256) (s : Store) (ns : String)
    (a b c : Candidate) (r : Request), r.valid →
    Prepared s ns (s.revision ns) (claim 14 x) a →
    Prepared s ns (s.revision ns + 1) (claim 18 y) b →
    Prepared s ns (s.revision ns + 1) r c →
    a.request.identity.attempt ≠ b.request.identity.attempt →
    a.request.identity.attempt ≠ c.request.identity.attempt →
    b.request.identity.attempt ≠ c.request.identity.attempt →
    s.revision ns + 1 < 2^64 - 1 →
    let t := SDKScalarContinuation.run control s x y a b c r
    let n := s.revision ns
    expectedExecution plan call hash old 14 (claim 14 x) ∧
    expectedExecution plan call hash 14 18 (claim 18 y) ∧
    t.first.appliedNow = Bool.true ∧
    t.first.reply = some ⟨a.request.identity, n + 1, Bool.true⟩ ∧
    t.first.store.revision ns = n + 1 ∧
    t.first.store.applied = (ns, [("cache/last", "14")]) :: s.applied ∧
    t.second.appliedNow = Bool.true ∧
    t.second.reply = some ⟨b.request.identity, n + 2, Bool.true⟩ ∧
    t.second.store.revision ns = n + 2 ∧
    t.second.store.applied = (ns, [("cache/last", "18")]) :: t.first.store.applied ∧
    t.rival.appliedNow = Bool.false ∧
    t.rival.reply = some ⟨c.request.identity, n + 2, Bool.false⟩ ∧
    t.rival.store.revision = t.second.store.revision ∧
    t.rival.store.applied = t.second.store.applied ∧
    t.rival.store.cache a.request.identity.attempt = t.first.reply ∧
    t.rival.store.cache b.request.identity.attempt = t.second.reply ∧
    t.rival.store.cache c.request.identity.attempt = t.rival.reply

run_cmd do
  let root := ``Noctium.SDKScalarContinuation.two_commits_then_conflict
  let .thmInfo proof ← getConstInfo root | throwError "expected a theorem {root}"
  let .defnInfo expected ← getConstInfo ``expectedContinuation |
    throwError "missing continuation statement"
  unless proof.levelParams.isEmpty do throwError "unexpected universe parameters in {root}"
  match Kernel.isDefEq (← getEnv) {} proof.type expected.value with
  | .ok Bool.true => pure ()
  | .ok Bool.false => throwError "wrong continuation proposition for {root}"
  | .error _ => throwError "kernel comparison failed for {root}"
  for ax in ← collectAxioms root do
    unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unapproved axiom {ax} in {root}"

/- Synthetic authenticated requests exercise the decoded journal model.
No runtime, private database or network receipt enters this check. -/
private def candidate (base : Nat) (attempt value : String) : Candidate :=
  let target : SDKRecovery.Target := ⟨attempt, "tx-" ++ value, "contract"⟩
  let reply : SDKRecovery.Reply := ⟨target, 7, "block", "state-" ++ value⟩
  let status : Status := ⟨target, .awaitingCas, reply, Bool.true, Bool.true, Bool.false, Bool.false⟩
  let digest := "digest-" ++ value
  { target, journalNamespace := "private", session := ⟨0, none, Bool.false⟩
    observed := status, committed := status, recoveryReply := reply
    request := ⟨⟨attempt, target.transaction, token base, digest⟩, "private", Bool.true,
      [("cache/last", value)]⟩
    requestDigest := digest }

private def initial (base : Nat) : Store :=
  ⟨fun _ => base, fun _ => none, [("other", [("other-key", "old")])]⟩

private def verify (control : Json) (base : Nat) : Except String Unit := do
  let s := initial base
  let a := candidate base "first" "14"
  let b := candidate (base + 1) "second" "18"
  let c := candidate (base + 1) "rival" "23"
  let t := SDKScalarContinuation.run control s 3 7 a b c (claim 23 9)
  let first : Receipt := ⟨a.request.identity, base + 1, Bool.true⟩
  let second : Receipt := ⟨b.request.identity, base + 2, Bool.true⟩
  let conflict : Receipt := ⟨c.request.identity, base + 2, Bool.false⟩
  let one := ("private", [("cache/last", "14")]) :: s.applied
  let two := ("private", [("cache/last", "18")]) :: one
  unless t.first.appliedNow && t.first.reply == some first &&
      t.first.store.revision "private" == base + 1 && t.first.store.applied == one &&
      t.second.appliedNow && t.second.reply == some second &&
      t.second.store.revision "private" == base + 2 && t.second.store.applied == two &&
      !t.rival.appliedNow && t.rival.reply == some conflict do
    throw "expected two commits followed by a stale-base conflict"
  let retained := fun (store : Store) =>
    store.revision "private" == base + 2 && store.revision "other" == base &&
    store.applied == two && store.cache "first" == some first &&
    store.cache "second" == some second && store.cache "rival" == some conflict
  unless retained t.rival.store do throw "conflict changed the write history or lost a receipt"
  for (r, request, receipt) in [(claim 23 9, c, conflict), (claim 14 3, a, first),
      (claim 18 7, b, second)] do
    let retry := handoff control r request t.rival.store
    unless !retry.appliedNow && retry.reply == some receipt && retained retry.store do
      throw "retry repeated a write or returned the wrong receipt"
  let rejected := fun (step : Step) =>
    !step.appliedNow && step.reply.isNone && step.store.applied == one &&
      step.store.revision "private" == base + 1 && step.store.cache "first" == some first &&
      (step.store.cache "second").isNone
  let alias := candidate (base + 1) "first" "18"
  let changed := {b with request := {b.request with writes := a.request.writes}}
  let wrongSpace := {b with journalNamespace := "other"}
  for bad in [alias, changed, wrongSpace] do
    unless rejected (handoff control (claim 18 7) bad t.first.store) do
      throw "second call accepted an aliased attempt, old write or crossed namespace"
  let oldRead := {claim 18 7 with firstRead := 14}
  unless rejected (handoff control oldRead b t.first.store) do
    throw "second call read the previous durable value through its new stage"

def main (args : List String) : IO Unit := do
  let [dir] := args | throw (IO.userError "expected SDK artifact directory")
  let readArtifact := fun suffix => IO.FS.readFile (System.FilePath.mk dir /
    ("TypedWitness.ScalarWitness.claim." ++ suffix))
  let control ← IO.ofExcept (Json.parse (← readArtifact "witness.control.json"))
  let plan ← IO.ofExcept (Json.parse (← readArtifact "impact.json"))
  let call ← IO.ofExcept (Json.parse (← readArtifact "zkir"))
  let binding ← IO.ofExcept (Json.parse (← IO.ofExcept (control.getObjValAs? String "binding")))
  unless SDKScalarControl.checked control && SDKScalarRelation.checked call &&
      (← IO.ofExcept (binding.getObjVal? "nativeRelation")) == call &&
      ImpactScheduleComparison.«matches» 4 plan SDKScalarImpact.referencePlan do
    throw (IO.userError "changed scalar control, relation or Impact plan")
  let maxRev := 2^64 - 1
  for base in [0, 1, maxRev - 2] do
    IO.ofExcept (verify control base)
  let full := SDKScalarContinuation.run control (initial (maxRev - 1)) 3 7
    (candidate (maxRev - 1) "first" "14") (candidate maxRev "second" "18")
    (candidate maxRev "rival" "23") (claim 23 9)
  unless full.first.appliedNow && !full.second.appliedNow && full.second.reply.isNone &&
      full.second.store.revision "private" == maxRev &&
      full.second.store.applied == full.first.store.applied &&
      (full.second.store.cache "second").isNone do
    throw (IO.userError "exhausted second call changed the journal")
  IO.println "Scalar continuation checked 14 then 18, stale conflict, retries, refusals and exhaustion."
