import proofs.ConfidentialTokenApproveWrite
import proofs.ConfidentialTokenBurnFromCaller

namespace OpenZeppelinPort.ConfidentialTokenApprove

open Noctium ConfidentialTokenMintSupply MintTrace
open ConfidentialTokenTransferConservation.TransferTrace
open ConfidentialTokenBurnFrom ConfidentialTokenOutputFrame

private def beforeEscrow := approveEntry.effects.zipIdx.take 29

private def requiredNames := ["accountId", "spender",
  "result.spenderCtC1X", "result.spenderCtC1Y", "result.spenderCtC2X", "result.spenderCtC2Y",
  "result.ownerCtC1X", "result.ownerCtC1Y", "result.ownerCtC2X", "result.ownerCtC2Y"]

private theorem prefix_shape : requiredNames.all (fun name =>
    beforeEscrow.all (fun i => keepsBinding name i.1 &&
      supportedGuard i.1 (callerGuard approveEntry i.2))) = _root_.Bool.true := by
  with_unfolding_all rfl

private theorem last_step : approveEntry.effects.zipIdx =
    beforeEscrow ++ [(approveWrite, 29)] := by
  with_unfolding_all rfl

private theorem write_action (ctx : EvalContext) (env : EvalEnv) (state : LedgerState) :
    (mint_semantics_helper% runGuardedEffectStep) (mintEffectContext ctx)
      env state approveWrite none =
      runEffectWithEnv (mintEffectContext ctx) approveWrite env state := by
  rw [(mint_semantics_helper% runGuardedEffectStep_unguarded)]
  mint_unfold_semantics runGuardedActiveEffect
  simp only [approveWrite, runEffectWithEnv, bind_pure_comp]
  rfl

/-- The guarded creation of an owner map and the conditional read of a past
allowance both preserve the original pair of keys and the new ciphertexts. -/
theorem approve_written_escrow (ctx : EvalContext) (env values outputs : EvalEnv)
    (state next : LedgerState) (owner spender : List Nat) (s1 s2 o1 o2 : Nat × Nat)
    (ownerAt : env.lookup "accountId" = some (.bytes 32 owner))
    (spenderAt : env.lookup "spender" = some (.bytes 32 spender))
    (v6 : values.lookup "result.spenderCtC1X" = some (.native s1.1))
    (v7 : values.lookup "result.spenderCtC1Y" = some (.native s1.2))
    (v8 : values.lookup "result.spenderCtC2X" = some (.native s2.1))
    (v9 : values.lookup "result.spenderCtC2Y" = some (.native s2.2))
    (v10 : values.lookup "result.ownerCtC1X" = some (.native o1.1))
    (v11 : values.lookup "result.ownerCtC1Y" = some (.native o1.2))
    (v12 : values.lookup "result.ownerCtC2X" = some (.native o2.1))
    (v13 : values.lookup "result.ownerCtC2Y" = some (.native o2.2))
    (circuit : approveEntry.circuit.run ctx env = .ok values)
    (run : approveEntry.run ctx env state = .ok (outputs, next)) :
    SpenderEscrow next owner spender s1 s2 ∧ OwnerEscrow next owner spender o1 o2 := by
  obtain ⟨_, legacy, v2, aligned, guarded⟩ := approve_operations
  have evaluated : ∃ finalEnv, runEffectsWithGuardsAndEnv (mintEffectContext ctx)
      approveEntry.effects approveEntry.effectGuards (values ++ env)
      (ConfidentialTokenBurn.initial state) = .ok (finalEnv, next) := by
    unfold Entrypoint.run at run
    cases disclosure : Disclosure.entrypoint approveEntry with
    | error diagnostic => rw [disclosure] at run; contradiction
    | ok accepted =>
      cases accepted
      rw [disclosure] at run
      simp only [Bind.bind, Except.bind] at run
      obtain ⟨other, computed, remaining⟩ := bind_ok run
      cases Except.ok.inj (computed.symm.trans circuit)
      obtain ⟨⟨finalEnv, finalState⟩, effects, returned⟩ := bind_ok remaining
      obtain ⟨_, _, doneRun⟩ := bind_ok returned
      cases doneRun
      rw [legacy, v2] at effects
      exact ⟨_, effects⟩
  obtain ⟨finalEnv, effects⟩ := evaluated
  have loop := entry_loop approveEntry _ _ _ _ _ aligned guarded effects
  rw [last_step] at loop
  obtain ⟨⟨before, input⟩, first, last⟩ := cut_loop approveEntry _ beforeEscrow _ _ _ loop
  have kept (name : String) (listed : name ∈ requiredNames) {v : Value}
      (found : (values ++ env).lookup name = some v) : before.lookup name = some v :=
    loop_keeps approveEntry (mintEffectContext ctx) name v beforeEscrow
      (values ++ env, ConfidentialTokenBurn.initial state) (before, input)
      (List.all_eq_true.mp prefix_shape _ listed) found first
  have projected (name : String) (listed : name ∈ requiredNames) {v : Value}
      (found : values.lookup name = some v) : before.lookup name = some v :=
    kept name listed (by simp [List.lookup_append, found])
  have ownerRead := (input_unshadowed ctx _ _ _ "accountId" circuit
    (by simp [ownerAt])).trans ownerAt
  have spenderRead := (input_unshadowed ctx _ _ _ "spender" circuit
    (by simp [spenderAt])).trans spenderAt
  rw [List.forIn_cons] at last
  obtain ⟨progress, action, finish⟩ := bind_ok last
  unfold callerStep at action
  obtain ⟨⟨after, updated⟩, active, yielded⟩ := bind_ok action
  cases yielded
  cases finish
  change (mint_semantics_helper% runGuardedEffectStep) (mintEffectContext ctx)
    before input approveWrite none = _ at active
  rw [write_action] at active
  exact approve_write_escrow _ before _ input _ owner spender s1 s2 o1 o2
    (kept _ (by decide) ownerRead) (kept _ (by decide) spenderRead)
    (projected _ (by decide) v6) (projected _ (by decide) v7)
    (projected _ (by decide) v8) (projected _ (by decide) v9)
    (projected _ (by decide) v10) (projected _ (by decide) v11)
    (projected _ (by decide) v12) (projected _ (by decide) v13) active

end OpenZeppelinPort.ConfidentialTokenApprove
