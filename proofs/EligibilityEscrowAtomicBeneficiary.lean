import proofs.EligibilityEscrowAtomicDecodedRefusal

namespace Noctium.EligibilityEscrowAtomicBeneficiary

open Verification NativeRelation AtomicPair
open EligibilityEscrowAtomicDecoded (snapshot)
open EligibilityEscrowAtomicDecodedRefusal (commit_none_iff_no_decoded settle_unchanged_iff_no_decoded)
open EligibilityEscrowAtomicPair (commit_fresh_iff pair)
open EligibilityEscrowAuthenticated (Child fundedChild)
open EligibilityEscrowCompositionProof (approved observedCredit)
open EligibilityEscrowLinkedFunctional (Scope)
open EligibilityEscrowPair (Artifacts Request State Verified expectedChild submit)

/-- The supplied child's beneficiary is checked independently of the routed
address, selector, commitment and tag. A mismatch preserves the entire
snapshot, even under fresh host acceptance. -/
theorem mismatched_beneficiary_refuses
    {ctx : EvalContext} {h q s child} {id : IntentId} {spent : List IntentId}
    (artifacts : Artifacts) (scope : Scope ctx h q s) (fresh : id ∉ spent)
    (different : child.beneficiary ≠ q.beneficiary.val) :
    (¬ ∃ evidence, Verified artifacts h q s evidence ∧ child = expectedChild s q evidence) ∧
    commit (pair ctx q child) id Bool.true (snapshot s.before spent) = none ∧
    settle (pair ctx q child) id Bool.true (snapshot s.before spent) = snapshot s.before spent := by
  have noExecution : ¬ ∃ evidence, Verified artifacts h q s evidence ∧
      child = expectedChild s q evidence := by
    rintro ⟨evidence, _, matched⟩
    exact different (congrArg Child.beneficiary matched)
  exact ⟨noExecution, (commit_none_iff_no_decoded artifacts scope fresh).mpr noExecution,
    (settle_unchanged_iff_no_decoded artifacts scope fresh).mpr noExecution⟩

private def word (n : Nat) := n :: List.replicate 31 0

private def fixtureHash : Hash := fun words => scalar ((words.map Fin.val).sum)

private def context : EvalContext :=
  { modulus := Field.modulus
    poseidon2 := fun domain credential beneficiary => .ok (scalar (domain + credential + beneficiary)).val
    transientHash := fun words => .ok (scalar words.sum).val }

private def funded : State :=
  ⟨⟨word 2, by decide, by decide⟩, scalar 7, scalar 33, Bool.false, scalar 42,
    .cell (NativeState.field zero)⟩

private def request : Request := ⟨scalar 11, scalar 7, scalar 33, scalar 9⟩

private theorem fixtureScope : Scope context fixtureHash request funded :=
  ⟨⟨⟨rfl, fun d c b => by simp [context, fixtureHash, Nat.add_comm, Nat.add_left_comm]⟩,
    rfl, rfl, rfl⟩, by decide, by decide⟩

set_option maxRecDepth 6000 in
/-- With the approved registry, selector, digest and tag unchanged, changing
only the child's beneficiary from 7 to 8 is rejected at child admission.
The correct child pays 42 from the same funded snapshot and uses the same
fresh intent ID. -/
theorem changed_child_beneficiary_control (artifacts : Artifacts) :
    let changed := {fundedChild with beneficiary := 8}
    let id : IntentId := word 41
    let spent : List IntentId := [word 40]
    let entering := snapshot funded.before spent
    let paid := snapshot (funded.after request) (id :: spent)
    changed.target = fundedChild.target ∧ changed.selector = fundedChild.selector ∧
      changed.commitment = fundedChild.commitment ∧ changed.tag = fundedChild.tag ∧
      changed.beneficiary ≠ fundedChild.beneficiary ∧
      submit context request changed entering.callee entering.caller =
        .error "child differs from source claim or supplied call" ∧
      (pair context request changed).first entering.caller = some (approved, paid.caller) ∧
      (pair context request changed).second approved entering.callee = none ∧
      commit (pair context request fundedChild) id Bool.true entering = some paid ∧
      observedCredit paid.caller = some 42 ∧
      commit (pair context request changed) id Bool.true entering = none ∧
      settle (pair context request changed) id Bool.true entering = entering := by
  dsimp only
  have fresh : word 41 ∉ [word 40] := by decide
  have wrong : ({fundedChild with beneficiary := 8} : Child).beneficiary ≠
      request.beneficiary.val := by decide
  have refusal := mismatched_beneficiary_refuses artifacts fixtureScope fresh wrong
  have accepted : commit (pair context request fundedChild) (word 41) Bool.true
      (snapshot funded.before [word 40]) =
      some (snapshot (funded.after request) [word 41, word 40]) := by
    apply (commit_fresh_iff fresh).mpr
    with_unfolding_all exact ⟨rfl, rfl⟩
  refine ⟨rfl, rfl, rfl, rfl, by decide, ?_, ?_, ?_, accepted, rfl, refusal.2⟩ <;>
    with_unfolding_all rfl

end Noctium.EligibilityEscrowAtomicBeneficiary
