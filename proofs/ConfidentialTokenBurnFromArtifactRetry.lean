import proofs.ConfidentialTokenBurnFromArtifactHistory

namespace OpenZeppelinPort.ConfidentialTokenBurnFrom.ArtifactRetry

open Noctium Verification NativeRelation
open ConfidentialTokenMintImpactMachine
open ConfidentialTokenMintImpactExecution
open ImpactScalarPrimitives (equal scalarType?)
open ArtifactHistory (Call applyCall)
open CompleteWitness (params readState)
open NativeEscrow (start)

variable {ctx : EvalContext} {env : EvalEnv} {d : ImpactBytes.Decoded}
  {xs : Ledger} {c : Call} {prior : List Cell} {m : Machine}

private theorem epoch_eq {a b : EpochWitness.Epoch}
    (modulus : ctx.modulus = Field.modulus)
    (actual : env.lookup "actualSpendEpoch" = some (.uint (2^64-1) a.val))
    (requested : env.lookup "spendEpoch" = some (.uint (2^64-1) b.val))
    (ok : evaluate ctx env (.eq (.ref "actualSpendEpoch") (.ref "spendEpoch")) =
      some (.bool Bool.true)) : a.val = b.val := by
  have cap : 2^64-1 ≤ ScalarPolicy.maxUint := by decide
  have fitsA : a.val ≤ 2^64-1 := Nat.le_sub_one_of_lt a.isLt
  have fitsB : b.val ≤ 2^64-1 := Nat.le_sub_one_of_lt b.isLt
  have smallA : a.val < Field.modulus := Nat.lt_trans a.isLt (by decide)
  have smallB : b.val < Field.modulus := Nat.lt_trans b.isLt (by decide)
  simp [evaluate,actual,requested,validated,valid,ImpactScalarPrimitives.canonical,modulus,cap,fitsA,fitsB,
    smallA,smallB,equal,scalarType?,guard] at ok
  exact beq_iff_eq.mp (Value.bool.inj (Option.some.inj ok))

theorem required (conditions : d.conditions = ImpactBytes.guards)
    (success : applyCall ctx d (start xs prior) c = some m) :
    ∃ s, readState ctx xs c.input c.owner = some s ∧
      c.requested.val = s.epochData.prior.getD 0 + 1 := by
  unfold applyCall start at success
  obtain ⟨s,loaded,run⟩ := Option.bind_eq_some_iff.mp success
  have src := CompleteWitness.read_sound loaded
  let e := ImpactOperands.environment (params c.input c.owner c.requested s) s c.outputs
  change ImpactArtifact.run ctx e d xs prior = some m at run
  unfold ImpactArtifact.run at run
  obtain ⟨_,modCheck,run⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨_,guards,_⟩ := Option.bind_eq_some_iff.mp run
  have modulus : ctx.modulus = Field.modulus := by
    unfold guard at modCheck
    split at modCheck <;> try contradiction
    exact beq_iff_eq.mp (by assumption)
  unfold guard at guards
  split at guards <;> try contradiction
  rename_i allPassed
  rw [conditions] at allPassed
  have atEpoch := of_decide_eq_true (List.all_eq_true.mp allPassed
    (.eq (.ref "actualSpendEpoch") (.ref "spendEpoch")) (by simp [ImpactBytes.guards]))
  have same := epoch_eq (a := s.epochData.next) (b := c.requested) modulus rfl rfl atEpoch
  exact ⟨s,loaded,same.symm.trans (LedgerCounter.resolve_iff.mp src.epochData).next⟩

private theorem previous {spender : List Nat} {n : Nat} {s : CompleteWitness.State}
    (stored : Successor.AtPath xs 8 c.owner spender (EpochInit.epochCell n))
    (loaded : readState ctx xs c.input c.owner = some s) (caller : s.d.caller = spender) :
    s.epochData.prior = some n := by
  obtain ⟨parents,children,root,outer,inner⟩ := stored
  have src := (CompleteWitness.read_sound loaded).epochData
  rw [caller] at src
  obtain ⟨slot,parentAt,childAt,_⟩ := LedgerCounter.resolve_iff.mp src
  cases Node.map.inj (Option.some.inj (slot.symm.trans root))
  cases h : s.epochData.previous with
  | none => rw [h,outer] at parentAt; contradiction
  | some es =>
    rw [h,outer] at parentAt
    cases Node.map.inj (Option.some.inj parentAt)
    rw [h,Option.getD_some,inner] at childAt
    cases v : s.epochData.prior with
    | none => rw [v] at childAt; contradiction
    | some p =>
      rw [v] at childAt
      cases Cell.u64.inj (Node.cell.inj (Option.some.inj childAt))
      rfl

/-- Even arbitrary supplied outputs cannot make an old, skipped or
overflowing counter pass the checked plan for the same pair. -/
theorem rejected {spender : List Nat} {n : Nat}
    (conditions : d.conditions = ImpactBytes.guards)
    (stored : Successor.AtPath xs 8 c.owner spender (EpochInit.epochCell n))
    (caller : ∀ s, readState ctx xs c.input c.owner = some s → s.d.caller = spender)
    (bad : c.requested.val ≠ n + 1 ∨ n = 2^64-1) (ctxPrior : List Cell) :
    applyCall ctx d (start xs ctxPrior) c = none := by
  cases result : applyCall ctx d (start xs ctxPrior) c with
  | none => rfl
  | some out =>
    obtain ⟨s,loaded,eq⟩ := required conditions result
    rw [previous stored loaded (caller _ loaded),Option.getD_some] at eq
    have small := c.requested.isLt
    omega

end OpenZeppelinPort.ConfidentialTokenBurnFrom.ArtifactRetry
