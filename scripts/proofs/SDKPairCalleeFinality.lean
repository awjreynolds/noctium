import proofs.SDKPairCalleeFinality

open Lean Noctium Noctium.Verification.NativeRelation
open Noctium.SDKPairCalleeFinality

run_cmd do
  let env ← getEnv
  for root in [``freeze_iff, ``refused, ``mismatch_refused, ``applied_iff, ``commit_once] do
    unless (env.find? root).any (·.isTheorem) do
      throwError "missing pair callee theorem {root}"
    for ax in ← collectAxioms root do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unapproved axiom {ax} in {root}"

-- Synthetic receipt and constant test oracles. Crossing the request bit
-- preserves native validity and the digest but must fail the handoff.
private def exercise : Except String Unit := do
  let f : SDKPairComposition.Forward := ⟨one, ⟨3, Bool.false⟩, 14⟩
  let p : SDKPairPending.Pending := ⟨5, "attempt", "schema", f.expected, f.request⟩
  let route := List.range 32
  let target : SDKRecovery.Target := ⟨p.attemptId, "tx", "callee"⟩
  let receipt : SDKRecovery.Reply := ⟨target, ⟨8, "block", "state"⟩⟩
  let status : SDKFinality.Status := ⟨target, .awaitingCas, receipt, Bool.true, Bool.true, Bool.false, Bool.false⟩
  let pin : Pin := ⟨⟨p.attemptId, "tx", "r0", "digest"⟩, "space", route, receipt⟩
  let reply := fun answer => SDKPairPending.valueResponse p (SDKPairABI.encodePair answer)
  let i : Invocation := ⟨pin, p, reply ⟨14, Bool.true⟩, SDKPairNativeJoin.emit route f one⟩
  let c : SDKFinality.Candidate :=
    ⟨target, pin.space, ⟨0, none, Bool.false⟩, status, status, receipt,
      ⟨pin.identity, pin.space, Bool.true, [("cache/last", "14")]⟩, "digest"⟩
  let s : SDKJournal.Store := ⟨fun _ => 0, fun _ => none, []⟩
  let run := handoff (fun _ => one) (fun _ => one)
  let lost := SDKFinality.dropAcknowledgement (run i c s)
  let other : SDKJournal.Request := ⟨⟨"later", "other", "r1", "next"⟩, pin.space, Bool.true, []⟩
  let delayed := SDKJournal.run lost.store [other]
  let retry := run i c delayed
  unless lost.appliedNow && lost.reply.isNone && !retry.appliedNow &&
      retry.reply == some ⟨pin.identity, 1, Bool.true⟩ && retry.store.revision pin.space == 2 &&
      retry.store.applied == [(pin.space, []), (pin.space, [("cache/last", "14")])] do
    throw "lost reply did not recover the original CAS receipt"
  let reject := fun (name : String) (inv : Invocation) (candidate : SDKFinality.Candidate) => do
    for store in [s, delayed] do
      let step := run inv candidate store
      unless !step.appliedNow && step.reply.isNone && step.store.applied == store.applied &&
          step.store.revision pin.space == store.revision pin.space &&
          step.store.cache p.attemptId == store.cache p.attemptId do
        throw s!"unexpected exchange for {name}"
  reject "wrong correlation" {i with pending := {p with requestId := 6}} c
  reject "failed provider" {i with reply := SDKPairPending.failureResponse p} c
  reject "wrong amount" {i with reply := reply ⟨13, Bool.true⟩} c
  reject "false answer" {i with reply := reply ⟨14, Bool.false⟩} c
  let different := {f with request := ⟨3, Bool.true⟩}
  reject "crossed request" {i with frame := SDKPairNativeJoin.emit route different one} c
  reject "different route" {i with frame := SDKPairNativeJoin.emit (route.reverse) f one} c
  reject "invalid native join" {i with frame := {i.frame with returns := []}} c
  let changed := {c.request with identity := {pin.identity with digest := "other"}}
  reject "identity" i {c with requestDigest := "other", request := changed}
  reject "wrong batch" i {c with request := {c.request with writes := [("cache/last", "13")]}}
  reject "missing receipt" i {c with observed := {status with receiptPresent := Bool.false}}
  let crossed := {target with address := "caller"}
  let wrong := {status with target := crossed, receipt := {receipt with target := crossed}}
  reject "callee" i {c with target := crossed, observed := wrong}
  for snapshot in [{receipt.snapshot with height := 9}, {receipt.snapshot with blockHash := "other"},
      {receipt.snapshot with stateHash := "other"}] do
    reject "changed finality" i {c with observed := {status with receipt := ⟨target, snapshot⟩}}

def main : IO Unit := do
  IO.ofExcept exercise
  IO.println "Pair callee checked 5 theorems, delayed retry and 14 refusals before and after CAS."
