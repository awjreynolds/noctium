import proofs.PrivateClaimNativeState
import Noctium.Compiler

/-! Pin the checked Impact lowering of the actual pruned claim entry. The
kernel proves the typed plan and its effect boundaries without a successful
lowering premise. Successful ZKIR emission and strict JSON decoding are
separate conditions. The replay driver checks both on ledger-only output. -/

set_option maxHeartbeats 4000000
set_option maxRecDepth 10000
namespace Noctium.PrivateClaimImpactLowering
open Backend.Impact

def compiledEntry := Passes.pruneEntrypoint PrivateClaimProofs.claimEntry
private def fieldRef (name : String) := Aligned.field (.ref name)
def expectedPlan : Plan := {
  operations := [
    .push (fieldRef "root"), .popeq (fieldRef "root"),
    .push (fieldRef "campaign"), .popeq (fieldRef "campaign"),
    .push (fieldRef "suppliedNullifier"), .popeq (fieldRef "suppliedNullifier"),
    .dup, .index 0, .popeq (fieldRef "storedRoot"),
    .dup, .index 1, .popeq (fieldRef "storedCampaign"),
    .dup, .index 2, .push (fieldRef "nullifier"), .member, .popeq (.bit Bool.false),
    .index 2 Bool.true, .push (fieldRef "nullifier"),
    .push (.field (.select (.bool Bool.true) (.native 1) (.native 0))) Bool.true,
    .insert 2]
  reads := [{name := "root", ty := .native}, {name := "campaign", ty := .native},
    {name := "suppliedNullifier", ty := .native}, {name := "storedRoot", ty := .native},
    {name := "storedCampaign", ty := .native}, {name := "_noctium_absence_5", ty := .bool}]
  guards := [
    .eq (.ref "storedRoot" : Expr .native) (.ref "root"),
    .eq (.ref "storedCampaign" : Expr .native) (.ref "campaign"),
    .eq (.ref "_noctium_absence_5" : Expr .bool) (.bool Bool.false)] }

theorem plan_and_boundaries :
    lowerWithEffectBoundaries PrivateClaim.state compiledEntry =
      .ok (expectedPlan, [9, 9, 12, 12, 17, 21]) := by
  with_unfolding_all rfl

theorem plan_lowered :
    Backend.Impact.lower PrivateClaim.state compiledEntry = .ok expectedPlan := by
  rw [Backend.Impact.lower, plan_and_boundaries]
  rfl

def planJson := Compiler.nativePlanJson TargetProfile.selected321 `PrivateClaim
  PrivateClaim.state PrivateClaim.constructor compiledEntry expectedPlan Bool.false

theorem checked (relation : Lean.Json) :
    Compiler.nativePlanJsonChecked TargetProfile.selected321 `PrivateClaim PrivateClaim.state
      PrivateClaim.constructor compiledEntry expectedPlan Bool.false [] (some relation) =
        .ok planJson := by
  with_unfolding_all rfl

theorem operations :
    planJson.getObjVal? "operations" = .ok (Compiler.nativeOperationsJson expectedPlan) :=
  Compiler.nativePlanJson_operations _ _ _ _ _ _ _ _

private theorem bind_ok {ε α β} {first : Except ε α} {next : α → Except ε β}
    {value : β} : (first >>= next) = .ok value ↔
    ∃ intermediate, first = .ok intermediate ∧ next intermediate = .ok value := by
  cases first <;> simp [Bind.bind, Except.bind]

/-- The strict decoder must return the independent symbolic plan whenever it succeeds.
The runtime control separately checks acceptance of the full metadata and operation tree. -/
theorem decoded (symbols : List Verification.NativeStateJson.SymbolicOp)
    (ok : Verification.NativeStateJson.decode planJson = .ok symbols) :
    symbols = PrivateClaimNativeState.symbolicPlan := by
  unfold Verification.NativeStateJson.decode at ok
  rw [operations] at ok
  simp only [bind_ok] at ok
  -- The decoder checks the header, state, ordered reads and guards before reading operations.
  iterate 15 obtain ⟨_, _, ok⟩ := ok
  obtain ⟨body, hbody, rows, hrows, h⟩ := ok
  cases hbody
  let expectedRows := (Compiler.nativeOperationsJson expectedPlan).getArr?.toOption.getD #[]
  have rowsExact : rows = expectedRows := Except.ok.inj (hrows.symm.trans (by with_unfolding_all rfl))
  subst rows
  exact Except.ok.inj (h.symm.trans (by with_unfolding_all rfl))

private theorem wrapper_plan {state : List StateDecl} {ep : Entrypoint}
    {rewrites : Backend.Zkir.Rewrites} {actual : Plan} {relation : Lean.Json}
    (produced : Backend.Zkir.lowerPrunedEntrypoint state ep rewrites = .ok (actual, relation)) :
    Backend.Impact.lower state ep = .ok actual := by
  unfold Backend.Zkir.lowerPrunedEntrypoint at produced
  simp only [bind_ok] at produced
  obtain ⟨plan, lowering, rest⟩ := produced
  cases pair : (Backend.Zkir.lowerEntrypointBody ep plan).run {} with
  | mk value result =>
    simp only [pair, bind_ok] at rest
    obtain ⟨_, _, emitted, _, final⟩ := rest
    have h : (Except.ok (plan, emitted) : Except Diagnostic (Plan × Lean.Json)) =
        .ok (actual, relation) := final
    cases Except.ok.inj h
    exact lowering

/-- Pin the plan selected by the production wrapper without reducing the ZKIR producer. -/
theorem emitted {actual : Plan} {relation : Lean.Json} {rewrites : Backend.Zkir.Rewrites}
    (produced : Backend.Zkir.lowerPrunedEntrypoint PrivateClaim.state compiledEntry rewrites =
      .ok (actual, relation)) :
    actual = expectedPlan ∧
    Compiler.nativePlanJsonChecked TargetProfile.selected321 `PrivateClaim PrivateClaim.state
      PrivateClaim.constructor compiledEntry actual Bool.false [] (some relation) =
        .ok planJson := by
  have exactPlan := Except.ok.inj ((wrapper_plan produced).symm.trans plan_lowered)
  exact ⟨exactPlan, exactPlan.symm ▸ checked relation⟩

end Noctium.PrivateClaimImpactLowering
