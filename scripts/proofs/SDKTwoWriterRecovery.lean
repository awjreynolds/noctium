import Lean
import proofs.SDKTwoWriterRecovery

open Lean Noctium.SDKJournal Noctium.SDKTwoWriterRecovery

run_cmd do
  let env ← getEnv
  for root in [``independent_recovery, ``mixed_reachable] do
    unless (env.find? root).any (·.isTheorem) do
      throwError "missing two-writer theorem {root}"
    for ax in ← Lean.collectAxioms root do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unapproved axiom {ax} in {root}"

private def initial : Store := ⟨fun k => if k = "left" then 4 else 9, fun _ => none, []⟩
private def left : Request := ⟨⟨"a", "shared", "r4", "da"⟩, "left", true, [("key", "a")]⟩
private def right (base : String) : Request :=
  ⟨⟨"b", "shared", base, "db"⟩, "right", true, [("key", "b")]⟩

example :
    let b := right "r9"
    let qs := [left, left, b, b, left]
    observations initial qs =
      [some (true, 5), some (true, 5), some (true, 10), some (true, 10), some (true, 5)] ∧
    (run initial qs).applied = [(b.space, b.writes), (left.space, left.writes)] := by decide

-- A subsequent right-side write cannot turn the old conflict into a commit.
example :
    let b := right "r8"
    let next := {right "r9" with identity := ⟨"c", "txC", "r9", "dc"⟩}
    let qs := [left, left, b, next, b, left]
    observations initial qs =
      [some (true, 5), some (true, 5), some (false, 9), some (true, 10),
       some (false, 9), some (true, 5)] ∧
    (run initial qs).applied = [(next.space, next.writes), (left.space, left.writes)] := by decide

-- Separate namespaces still share attempt keys.
example :
    let crossed := {right "r9" with identity := ⟨"a", "shared", "r9", "db"⟩}
    observations initial [left, crossed] = [some (true, 5), none] := by decide
