import Noctium.Verification.AtomicPair

namespace Noctium.Verification.AtomicSiblings

open AtomicPair

variable {A B Claim : Type}
  (caller : A → Option (List Claim × A)) (step : B → Claim → Option B)

def ordered : Pair A B (List Claim) :=
  ⟨caller, fun claims state => claims.foldlM step state⟩

variable {id : IntentId} {accepted : Bool} {s t : Snapshot A B}

theorem committed :
    commit (ordered caller step) id accepted s = some t ↔
      accepted = true ∧ id ∉ s.spent ∧ t.spent = id :: s.spent ∧
      ∃ claims, caller s.caller = some (claims, t.caller) ∧
        claims.foldlM step s.callee = some t.callee :=
  AtomicPair.committed _

theorem replay (h : commit (ordered caller step) id accepted s = some t) (decision : Bool) :
    settle (ordered caller step) id decision t = t :=
  AtomicPair.replay _ h decision

theorem sibling_failure {before after : List Claim} {claim : Claim} {a : A} {b : B}
    (first : caller s.caller = some (before ++ claim :: after, a))
    (prefixOk : before.foldlM step s.callee = some b)
    (failed : step b claim = none) :
    settle (ordered caller step) id accepted s = s := by
  apply AtomicPair.callee_failure _ first
  simp [ordered, List.foldlM_append, prefixOk, failed]

end Noctium.Verification.AtomicSiblings
