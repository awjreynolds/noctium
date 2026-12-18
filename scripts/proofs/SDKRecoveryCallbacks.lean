import Lean
import proofs.SDKRecoveryCallbacks

open Noctium.SDKRecovery Noctium.SDKRecoveryCallbacks

run_cmd do
  let env ← Lean.getEnv
  for root in [``both_starts_revoke, ``ordered, ``old_independent, ``cancellation_first,
      ``invalid_current, ``ready_current, ``Noctium.SDKRecoveryCallbacks.crossed_two_run] do
    unless (env.find? root).any (·.isTheorem) do
      throwError "missing callback observer theorem {root}"
    for ax in ← Lean.collectAxioms root do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unapproved axiom {ax} in {root}"

private def digest (c : Char) := String.ofList (List.replicate 64 c)

private def target : Target := ⟨digest 'e', digest 'f', digest '1'⟩
private def pin : Finality := ⟨7, digest 'a', digest 'b'⟩

private def replies : List (String × Reply) := [
  ("match", ⟨target, pin⟩),
  ("attempt", ⟨{target with attempt := digest '2'}, pin⟩),
  ("transaction", ⟨{target with transaction := digest '3'}, pin⟩),
  ("address", ⟨{target with address := digest '4'}, pin⟩),
  ("height", ⟨target, {pin with height := 8}⟩),
  ("hash", ⟨target, {pin with blockHash := digest 'c'}⟩),
  ("state", ⟨target, {pin with stateHash := digest 'd'}⟩)]

private def project (view : Observation) : List String :=
  let outcome := match view.outcome with
    | .uncertain => "uncertain"
    | .invalid => "invalid_reply"
    | .ready => "ready"
  [outcome, (view.authorized.map Finality.stateHash).getD "none"]

private def bit (b : Bool) := if b then "1" else "0"

private def exercise (order : Order) (pinned : Bool) (old new : Callback) : IO Trace := do
  let s : Session := ⟨0, if pinned then some pin else none, pinned⟩
  let (trace, final) := run target s old new order
  let crossed := new.reply.target != target || (pinned && new.reply.snapshot != pin)
  let outcome : Outcome := if new.cancelled then .uncertain else if crossed then .invalid else .ready
  let allowed := if outcome == .ready then some new.reply.snapshot else none
  let retained := if pinned then some pin else allowed
  unless (readPin (start s)).isNone && (readPin (start (start s))).isNone &&
      trace == expected order outcome allowed && final.latest == 2 && final.pinned == retained &&
      final.readable == allowed.isSome && readPin final == allowed do
    throw (IO.userError "wrong callback decision, immutable pin or read permission")
  return trace

-- TSV fields are the order, prior pin, cancellation bits, reply variants,
-- then the outcome and authorized state digest after each settlement.
def main : IO Unit := do
  let mut count := 0
  for (name, order) in [("old-first", Order.oldFirst), ("new-first", Order.newFirst)] do
    for pinned in [false, true] do
      for a in [false, true] do
        for b in [false, true] do
          for (left, old) in replies do
            for (right, new) in replies do
              let trace ← exercise order pinned ⟨a, old⟩ ⟨b, new⟩
              let schedule := [name, bit pinned, bit a, bit b, left, right]
              IO.println (String.intercalate "\t" (schedule ++ project trace.1 ++ project trace.2))
              count := count + 1
  unless count == 784 do throw (IO.userError "incomplete callback matrix")
