import proofs.SDKReceiptIdentity
import Lean

open Lean Noctium.SDKReceiptIdentity Noctium.SDKFinality Noctium.SDKRecovery

run_cmd do
  let env ← getEnv
  for root in [``accepted_iff, ``changed_head_invalid, ``published_iff, ``published_identity,
      ``pinned_recovery_iff, ``recovery_iff, ``changed_snapshot_refused] do
    unless (env.find? root).any (·.isTheorem) do
      throwError "missing SDK receipt theorem {root}"
    for ax in ← Lean.collectAxioms root do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unapproved axiom {ax} in {root}"

-- Synthetic decoded fields. Heights match the above-safe-integer TypeScript test.
private def target : Target := ⟨"attempt", "transaction", "address"⟩
private def inclusion : Finality := ⟨9007199254740993, "block", "state"⟩
private def firstHead : Head := ⟨inclusion.height, inclusion.blockHash⟩
private def laterHead : Head := ⟨9007199254740995, "later"⟩

private def native (head : Head) (snapshot : Finality) (done : Bool) : Native :=
  ⟨⟨target, if done then .committed else .awaitingCas, ⟨target, snapshot⟩,
    true, true, done, done⟩, head⟩

private def attempt (head : Head) (snapshot : Finality) :=
  published target (native head snapshot false) (native head snapshot true)

private def verify : Except String Unit := do
  let some first := attempt firstHead inclusion | throw "missing initial receipt"
  let some later := attempt laterHead inclusion | throw "missing later receipt"
  let old : Session := ⟨1, some first.snapshot, true⟩
  unless first.snapshot == inclusion && later.snapshot == first.snapshot &&
      decide (recoveryAccepted target old later) do
    throw "head advancement changed recovery identity"
  let seen := native laterHead inclusion false
  for head in [{laterHead with height := laterHead.height + 1}, {laterHead with blockHash := "other"}] do
    let commit := native head inclusion true
    unless decide (checkCommit seen commit = .invalidReply) &&
        decide (transactSurface true (checkCommit seen commit) = .uncertain) &&
        (published target seen commit).isNone do
      throw "head change within commit escaped"
  for snapshot in [{inclusion with height := inclusion.height + 1},
      {inclusion with blockHash := "other"}, {inclusion with stateHash := "other"}] do
    unless (published target seen (native laterHead snapshot true)).isNone do
      throw "crossed inclusion within commit escaped"
    let some crossed := attempt laterHead snapshot | throw "expected a well-formed crossed receipt"
    let (after, result) := recoveryResult target old crossed
    unless decide (result = .invalid) && (readPin after).isNone && after.pinned == old.pinned do
      throw "crossed recovery changed the pin or left reads enabled"
  for snapshot in [{inclusion with height := 0}, {inclusion with height := laterHead.height + 1},
      {inclusion with height := laterHead.height}, {inclusion with blockHash := laterHead.blockHash}] do
    unless !(decide (observed target (native laterHead snapshot false))) &&
        (attempt laterHead snapshot).isNone do
      throw "invalid height or hash relation escaped"

def main : IO Unit := do
  IO.ofExcept verify
  IO.println "SDK receipt identity checked 7 theorems, head advancement and 12 refusals."
