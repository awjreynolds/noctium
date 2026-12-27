import proofs.SDKScalarImpact
import proofs.SDKScalarSecondRecovery

open Lean Noctium
open Noctium.SDKScalarContinuation (claim Prepared)
open Noctium.SDKScalarSecondRecovery
open Noctium.SDKFinality (Candidate Status precommitAuthorized)
open Noctium.SDKPersistence (Entry maxRevision)
open Noctium.SDKJournal (Store Receipt token exchange)
open Noctium.SDKCommitRecovery (Attempt awaiting ready unchanged finishCommit committed resume)
open Noctium.SDKDelayedAcceptance (Slot accept)
open Noctium.SDKTransactionSurface (Signal)
open Noctium.SDKPendingProgress (Event interrupted)

/- Check all three types independently of the declarations in the imported module. -/
private def refusal : Prop :=
  ∀ (a : Attempt) (saved : Slot) (fresh : Option Candidate) (s : Store) (encode : Encoder),
    (∀ c, fresh = some c →
      ¬ (saved.phase = .awaitingCas ∧ a.cas = none ∧ ready a saved.stored c)) →
    reopen a saved fresh s encode = unchanged a s

private def retainedBarriers : Prop :=
  ∀ (a : Attempt) (e : Entry) (c : Candidate) (s : Store) (encode : Encoder),
    a.cas = none → ready a e c →
    let slot : Slot := ⟨.awaitingCas, e⟩
    let ack := accept slot e.revision a.stored.bytes
    ack = .retained e.revision ∧
    SDKDelayedAcceptance.handoff ack slot a.stored.bytes c s = some (exchange s c.request) ∧
    reopen a slot (some c) s encode = finishCommit a (exchange s c.request) encode Bool.true

private def recovery : Prop :=
  ∀ (control : Json), SDKScalarControl.checked control = Bool.true →
  ∀ (s : Store) (ns : String) (a b : Candidate) (x y : Fin 256),
    Prepared s ns (s.revision ns) (claim 14 x) a →
    Prepared s ns (s.revision ns + 1) (claim 18 y) b →
    a.request.identity.attempt ≠ b.request.identity.attempt →
    s.revision ns + 1 < maxRevision →
  ∀ (submitted : Entry) (bytes : SDKPersistence.Bytes) (encode : Encoder),
    0 < submitted.revision → submitted.revision + 1 < maxRevision →
    bytes ≠ submitted.bytes →
    encode ⟨b.request.identity, s.revision ns + 2, Bool.true⟩ ≠ bytes →
    b.observed.phase = .awaitingCas →
  ∀ (again done : Status),
    precommitAuthorized {b with observed := again} → again.phase = .awaitingCas →
    precommitAuthorized {b with observed := done} → done.phase = .committed →
  ∀ (lag : List Signal) (tail : List Event),
    let one := SDKScalarFinality.handoff control (claim 14 x) a s
    let stop := pause one.store submitted bytes b (interrupted lag tail).2
    let attempt := awaiting stop.saved.stored b
    let receipt : Receipt := ⟨b.request.identity, s.revision ns + 2, Bool.true⟩
    let fresh := {b with observed := again}
    let next := reopen attempt stop.saved (some fresh) stop.store encode
    let retry := resume next.attempt next.attempt.stored {b with observed := done}
      next.store encode Bool.true Bool.true
    one.appliedNow = Bool.true ∧
    one.store.applied = (ns, [("cache/last", "14")]) :: s.applied ∧
    one.store.revision ns = s.revision ns + 1 ∧
    stop.decision = .written ⟨submitted.revision + 1, bytes⟩ ∧
    stop.saved = ⟨.awaitingCas, submitted.revision + 1, bytes⟩ ∧
    stop.exchangeRequested = none ∧ stop.store = one.store ∧
    stop.store.cache b.request.identity.attempt = none ∧
    reopen attempt stop.saved none stop.store encode = unchanged attempt stop.store ∧
    next.store = (SDKScalarFinality.handoff control (claim 18 y) fresh stop.store).store ∧
    next.called = Bool.true ∧ next.appliedNow = Bool.true ∧
    next.acknowledged = some receipt ∧ next.attempt = committed attempt receipt (encode receipt) ∧
    next.store.applied = (ns, [("cache/last", "18")]) :: one.store.applied ∧
    next.store.revision ns = s.revision ns + 2 ∧
    next.store.cache a.request.identity.attempt = one.reply ∧
    next.store.cache b.request.identity.attempt = some receipt ∧
    retry = ⟨next.attempt, next.store, Bool.false, Bool.false, some receipt⟩

run_cmd do
  for (root, spec) in [(``refused, ``refusal), (``barriers, ``retainedBarriers),
      (``interrupted_second, ``recovery)] do
    let .thmInfo proof ← getConstInfo root | throwError "expected a theorem {root}"
    let .defnInfo expected ← getConstInfo spec | throwError "missing statement {spec}"
    unless proof.levelParams.isEmpty do throwError "unexpected universes in {root}"
    match Kernel.isDefEq (← getEnv) {} proof.type expected.value with
    | .ok Bool.true => pure ()
    | .ok Bool.false => throwError "wrong recovery proposition for {root}"
    | .error _ => throwError "kernel comparison failed for {root}"
    for ax in ← collectAxioms root do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {root}"

/- These records stand for host-authenticated requests. No runtime database,
network, wallet or real receipt enters the examples. -/
private def candidate (base : Nat) (name value : String) : Candidate :=
  let target : SDKRecovery.Target := ⟨name, "tx-" ++ value, "address"⟩
  let reply : SDKRecovery.Reply := ⟨target, 7, "block", "state-" ++ value⟩
  let status : Status := ⟨target, .awaitingCas, reply, Bool.true, Bool.true, Bool.false, Bool.false⟩
  let digest := "digest-" ++ value
  { target, journalNamespace := "vault", session := ⟨0, none, Bool.false⟩
    observed := status, committed := status, recoveryReply := reply
    request := ⟨⟨name, target.transaction, token base, digest⟩, "vault", Bool.true,
      [("cache/last", value)]⟩
    requestDigest := digest }

private def encode (r : Receipt) := (reprStr r).toUTF8.data.toList

private def verify (control : Json) (base n : Nat) : Except String Unit := do
  let s : Store := ⟨fun _ => base, fun _ => none, []⟩
  let a := candidate base "one" "14"
  let b := candidate (base + 1) "two" "18"
  let one := SDKScalarFinality.handoff control (claim 14 3) a s
  let submitted : Entry := ⟨n, [1]⟩
  let released := (interrupted [.clear, .failed] [.deliver .clear, .cleanup]).2
  let stop := pause one.store submitted [2] b released
  let first : Receipt := ⟨a.request.identity, base + 1, Bool.true⟩
  let before := fun (store : Store) =>
    store.revision "vault" == base + 1 && store.applied == [("vault", [("cache/last", "14")])] &&
    store.cache "one" == some first && (store.cache "two").isNone
  unless one.appliedNow && before one.store && released == [.aborted] &&
      stop.saved == ⟨.awaitingCas, n + 1, [2]⟩ && stop.decision == .written stop.saved.stored &&
      stop.exchangeRequested.isNone && before stop.store do
    throw "abort at Accepted failed to preserve the first store and durable second attempt"
  let uninterrupted := pause one.store submitted [2] b [.clear]
  unless (uninterrupted.exchangeRequested.map (·.appliedNow)) == some Bool.true do
    throw "successful callback did not reach the exchange"
  let attempt := awaiting stop.saved.stored b
  let refused := fun (saved : Slot) (fresh : Option Candidate) =>
    let result := reopen attempt saved fresh stop.store encode
    !result.called && !result.appliedNow && result.acknowledged.isNone &&
      result.attempt == attempt && before result.store
  let crossed := {b with observed := a.observed}
  let missing := {b with observed := {b.observed with receiptPresent := Bool.false}}
  let oldBatch := {b with request := {b.request with writes := a.request.writes}}
  let alias := candidate (base + 1) "one" "18"
  for denied in [none, some crossed, some missing, some oldBatch, some alias] do
    unless refused stop.saved denied do throw "recovery exchanged without a correlated fresh observation"
  for denied in [{stop.saved with phase := .committed},
      {stop.saved with stored := ⟨n + 2, [2]⟩}, {stop.saved with stored := ⟨n + 1, [3]⟩}] do
    unless refused denied (some b) do throw "recovery used an obsolete Accepted entry"
  let receipt : Receipt := ⟨b.request.identity, base + 2, Bool.true⟩
  let next := reopen attempt stop.saved (some b) stop.store encode
  let after := fun (store : Store) =>
    store.revision "vault" == base + 2 && store.revision "other" == base &&
    store.applied == ("vault", [("cache/last", "18")]) :: one.store.applied &&
    store.cache "one" == some first && store.cache "two" == some receipt
  unless next.called && next.appliedNow && next.acknowledged == some receipt &&
      next.attempt.cas == some receipt && next.attempt.stored == ⟨n + 2, encode receipt⟩ &&
      after next.store do
    throw "recovery missed the second commit or changed the first receipt"
  let done := {b with observed := {b.observed with phase := .committed}}
  let retry := resume next.attempt next.attempt.stored done next.store encode Bool.true Bool.true
  unless !retry.called && !retry.appliedNow && retry.acknowledged == some receipt &&
      retry.attempt == next.attempt && after retry.store do
    throw "committed reload changed the durable result or repeated the private exchange"

def main (args : List String) : IO Unit := do
  let [dir] := args | throw (IO.userError "expected SDK artifact directory")
  let planPath := System.FilePath.mk dir / "TypedWitness.ScalarWitness.claim.impact.json"
  let rawPlan ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile planPath))
  unless Noctium.SDKScalarImpact.matchesPlan rawPlan do
    throw (IO.userError "unexpected ScalarWitness plan")
  let file := System.FilePath.mk dir / "TypedWitness.ScalarWitness.claim.witness.control.json"
  let control ← IO.ofExcept (Json.parse (← IO.FS.readFile file))
  unless SDKScalarControl.checked control do throw (IO.userError "unexpected scalar control")
  for (base, n) in [(0, 2), (1, 2), (maxRevision - 2, 9), (1, maxRevision - 2)] do
    IO.ofExcept (verify control base n)
  IO.println "Second scalar call checked three theorems, Accepted interruption, fresh recovery and committed reload."
