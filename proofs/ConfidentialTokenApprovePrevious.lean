import proofs.ConfidentialTokenApprovePreviousRead
import proofs.ConfidentialTokenBurnFromCaller
import proofs.ConfidentialTokenBurnPrefix

namespace OpenZeppelinPort.ConfidentialTokenApprove

open Noctium ConfidentialTokenMintSupply MintTrace ConfidentialTokenOutputFrame
open ConfidentialTokenBurnFrom Previous
open ConfidentialTokenBurn (readOnly reads_preserve)

private def prior := approveEntry.effects.zipIdx.take 19
private def assertions := coordinateChecks.zipIdx 23

private theorem source_shape : approveEntry.effects.zipIdx =
    prior ++ ((ownerMember, 19) :: (createMap, 20) :: (spenderMember, 21) ::
      (escrowRead, 22) :: (assertions ++ approveEntry.effects.zipIdx.drop 27)) ∧
    callerGuard approveEntry 19 = none ∧ callerGuard approveEntry 20 = some creationGuard ∧
    callerGuard approveEntry 21 = none ∧ callerGuard approveEntry 22 = some readGuard := by
  with_unfolding_all exact ⟨rfl, rfl, rfl, rfl, rfl⟩

private theorem next_step {ctx : EvalContext} {env : EvalEnv} {state : LedgerState}
    {finish : EvalEnv × LedgerState} {effect : Effect} {index : Nat}
    {tail : List (Effect × Nat)} {guard : Option (Expr .bool)}
    (guardAt : callerGuard approveEntry index = guard)
    (loop : forIn ((effect,index) :: tail) (env,state) (callerStep approveEntry ctx) = .ok finish) :
    ∃ e s, (mint_semantics_helper% runGuardedEffectStep) ctx env state effect guard = .ok (e,s) ∧
      forIn tail (e,s) (callerStep approveEntry ctx) = .ok finish := by
  rw [List.forIn_cons] at loop
  obtain ⟨_, step, rest⟩ := bind_ok loop
  unfold callerStep at step
  obtain ⟨⟨e,s⟩, evaluated, yielded⟩ := bind_ok step
  cases yielded
  exact ⟨e, s, guardAt ▸ evaluated, rest⟩

private theorem read_loop {ctx : EvalContext} {env : EvalEnv} {state : LedgerState}
    {finish : EvalEnv × LedgerState} {items : List (Effect × Nat)}
    (ordinary : items.all (fun i => (callerGuard approveEntry i.2).isNone && readCheck i.1) =
      Bool.true)
    (loop : forIn items (env,state) (callerStep approveEntry (mintEffectContext ctx)) = .ok finish) :
    runEffectsWithEnv (mintEffectContext ctx) (items.map Prod.fst) env state = .ok finish := by
  induction items generalizing env state with
  | nil => exact loop
  | cons head tail ih =>
    obtain ⟨effect, index⟩ := head
    simp only [List.all_cons, Bool.and_eq_true, Option.isNone_iff_eq_none] at ordinary
    obtain ⟨e, s, step, rest⟩ := next_step ordinary.1.1 loop
    rw [(mint_semantics_helper% runGuardedEffectStep_unguarded), active_read _ _ _ _ ordinary.1.2]
      at step
    rw [List.map_cons, Verification.SourceEffects.runEffectsWithEnv_cons_unpaged
      (mintEffectContext ctx) rfl rfl, step]
    exact ih ordinary.2 rest

private theorem checked_previous {ctx : EvalContext} {env : EvalEnv} {state : LedgerState}
    {finish : EvalEnv × LedgerState} {owner spender : List Nat} {one two : Nat × Nat}
    (ownerAt : env.lookup "accountId" = some (.bytes 32 owner))
    (spenderAt : env.lookup "spender" = some (.bytes 32 spender))
    (oneAt : env.lookup "previousOwnerC1" = some (.jubjubPoint one.1 one.2))
    (twoAt : env.lookup "previousOwnerC2" = some (.jubjubPoint two.1 two.2))
    (fresh : ∀ name ∈ ownerFields, env.lookup name = none)
    (loop : forIn ((ownerMember, 19) :: (createMap, 20) :: (spenderMember, 21) ::
      (escrowRead, 22) :: (assertions ++ approveEntry.effects.zipIdx.drop 27))
      (env,state) (callerStep approveEntry (mintEffectContext ctx)) = .ok finish) :
    OwnerEscrow state owner spender one two ∨
      NoAllowance state owner spender ∧ one = (0,1) ∧ two = (0,1) := by
  obtain ⟨_, g19, g20, g21, g22⟩ := source_shape
  obtain ⟨_, _, ownerTest, loop1⟩ := next_step g19 loop
  obtain ⟨_, _, create, loop2⟩ := next_step g20 loop1
  obtain ⟨_, _, allowanceTest, loop3⟩ := next_step g21 loop2
  obtain ⟨_, _, record, loop4⟩ := next_step g22 loop3
  rw [(mint_semantics_helper% runGuardedEffectStep_unguarded), active_read _ _ _ _ rfl] at ownerTest
  rw [(mint_semantics_helper% runGuardedEffectStep_unguarded), active_read _ _ _ _ rfl] at allowanceTest
  obtain ⟨hasOwner, hasAllowance, rfl, present, missing⟩ :=
    membership_result ownerAt spenderAt ownerTest create allowanceTest
  obtain ⟨_, controls, _⟩ := cut_loop approveEntry _ assertions _ _ _ loop4
  have checks := read_loop (by with_unfolding_all rfl) controls
  rw [assertions, List.zipIdx_map_fst] at checks
  refine previous_result (by simpa [ownerEnv, List.lookup] using ownerAt)
    (by simpa [ownerEnv, List.lookup] using spenderAt)
    (by simpa [ownerEnv, List.lookup] using oneAt)
    (by simpa [ownerEnv, List.lookup] using twoAt) ?_ present missing record checks
  intro name listed
  have original := fresh name listed
  simp only [ownerFields, List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with rfl | rfl | rfl | rfl <;> exact original

set_option maxHeartbeats 1200000 in
/-- A successful approval refunds the two owner points already in escrow.
If the entering ledger lacks this exact allowance, both supplied points
must instead be the identity coordinates. -/
theorem approve_previous_owner (ctx : EvalContext) (env outputs values : EvalEnv)
    (state next : LedgerState) (owner spender : List Nat) (one two : Nat × Nat)
    (ownerAt : env.lookup "accountId" = some (.bytes 32 owner))
    (spenderAt : env.lookup "spender" = some (.bytes 32 spender))
    (oneAt : env.lookup "previousOwnerC1" = some (.jubjubPoint one.1 one.2))
    (twoAt : env.lookup "previousOwnerC2" = some (.jubjubPoint two.1 two.2))
    (circuit : approveEntry.circuit.run ctx env = .ok values)
    (run : approveEntry.run ctx env state = .ok (outputs, next)) :
    OwnerEscrow state owner spender one two ∨
      NoAllowance state owner spender ∧ one = (0,1) ∧ two = (0,1) := by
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
  rw [source_shape.1] at loop
  obtain ⟨⟨middle, ledger⟩, first, rest⟩ := cut_loop approveEntry _ prior _ _ _ loop
  have before := read_loop (by with_unfolding_all rfl) first
  have frame := fun name ok =>
    reads_preserve name (mintEffectContext ctx) rfl rfl (prior.map Prod.fst)
      (values ++ env) middle (ConfidentialTokenBurn.initial state) ledger ok before
  obtain ⟨rfl, _⟩ := frame "accountId" (by with_unfolding_all rfl)
  have input (name : String) {v : Value} (given : env.lookup name = some v)
      (ok : (prior.map Prod.fst).all (readOnly name) = Bool.true) : middle.lookup name = some v :=
    (frame name ok).2.trans ((input_unshadowed ctx _ _ _ name circuit (by simp [given])).trans given)
  have unused := approve_read_fresh circuit ownerFields (by with_unfolding_all rfl)
  have fresh : ∀ name ∈ ownerFields, middle.lookup name = none := by
    intro name listed
    have ok : (prior.map Prod.fst).all (readOnly name) = Bool.true := by
      simp only [ownerFields, List.mem_cons, List.not_mem_nil, or_false] at listed
      rcases listed with rfl | rfl | rfl | rfl <;> with_unfolding_all rfl
    exact (frame name ok).2.trans (unused name listed)
  exact checked_previous (state := ConfidentialTokenBurn.initial state) (one := one) (two := two)
    (input _ ownerAt (by with_unfolding_all rfl))
    (input _ spenderAt (by with_unfolding_all rfl))
    (input _ oneAt (by with_unfolding_all rfl)) (input _ twoAt (by with_unfolding_all rfl)) fresh rest

end OpenZeppelinPort.ConfidentialTokenApprove
