import proofs.ConfidentialTokenBurnFromImpactArtifact

namespace OpenZeppelinPort.ConfidentialTokenBurnFrom.EscrowFrame

open Noctium Verification NativeRelation
open ConfidentialTokenMintImpactMachine
open NativeEscrow (Entries)
open SourceEncoding (Roots)
open SourceImpact (Executes writtenLedger)

open PairFrame (lookup)

private theorem same_slot {xs ys : Ledger} {slot : Nat}
    (eq : xs[slot]? = ys[slot]?) (a b : List Nat) :
    lookup xs slot a b = lookup ys slot a b := by
  unfold lookup
  rw [eq]

theorem preserved {ctx : EvalContext} {env : EvalEnv} {raw : Lean.Json}
    {r : Roots} {s : CompleteWitness.State} {owner : List Nat}
    {w : Assignment} {prior : List Cell} {final : Ledger}
    (execution : Executes ctx env raw r s owner w prior final)
    (a b : List Nat) (ne : a ≠ owner ∨ b ≠ s.d.caller) :
    lookup final 7 a b = lookup r.ledger 7 a b ∧
    lookup final 8 a b = lookup r.ledger 8 a b := by
  obtain ⟨_,_,_,_,_,_,_,_,ys,parents,children,allowances,
    _,_,_,_,_,_,_,found,frame,root,inner,_,_,_,_,_,_,_,rfl,_⟩ := execution
  have advanced := PairFrame.advance root inner s.d.caller s.epochData.next.val
  have slot : (SpendEpoch.advance ys parents children owner s.d.caller s.epochData.next.val)[7]? =
      some (.map r.accounts) := (advanced.slots 7 (by decide)).trans (frame.slots 7 (by decide))
  unfold writtenLedger
  constructor
  · refine (same_slot (List.getElem?_set_ne (by decide : 6 ≠ 7)) a b).trans ?_
    refine Eq.trans (PairFrame.write_pair 7 slot found _ a b ne) ?_
    exact same_slot (slot.trans (show some (.map r.accounts) = r.ledger[7]? from rfl)) a b
  · refine (same_slot (List.getElem?_set_ne (by decide : 6 ≠ 8)) a b).trans ?_
    refine (same_slot (List.getElem?_set_ne (by decide : 7 ≠ 8)) a b).trans ?_
    exact (frame.trans advanced).others a b ne

end OpenZeppelinPort.ConfidentialTokenBurnFrom.EscrowFrame
