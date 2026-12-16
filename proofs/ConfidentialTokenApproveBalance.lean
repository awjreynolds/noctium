import proofs.ConfidentialTokenApproveLedger
import proofs.ConfidentialTokenBurnFromRead
import proofs.ConfidentialTokenBurnKey

namespace OpenZeppelinPort.ConfidentialTokenApprove

open Noctium ConfidentialTokenMintSupply MintTrace ConfidentialTokenOutputFrame
open ConfidentialTokenBurnFrom ConfidentialTokenTransferLedger
open ConfidentialTokenBurn (burnAccountPath readOnly reads_preserve)

private def oldNames := ["oldBalance_c1x", "oldBalance_c1y", "oldBalance_c2x", "oldBalance_c2y"]

private def balanceChecks : List Effect := [
  .readCompositePath "balances" "oldBalance" (burnAccountPath 824 19)
    (.structure "OpenZeppelinPort.ConfidentialToken.SpendableCiphertext")
    (oldNames.map fun name => (name, Ty.native)),
  .require (.eq (.ref "oldBalance_c1x") (.jubjubCoordinate (.ref "balanceC1") 0)),
  .require (.eq (.ref "oldBalance_c1y") (.jubjubCoordinate (.ref "balanceC1") 1)),
  .require (.eq (.ref "oldBalance_c2x") (.jubjubCoordinate (.ref "balanceC2") 0)),
  .require (.eq (.ref "oldBalance_c2y") (.jubjubCoordinate (.ref "balanceC2") 1))]

private theorem balance_checks_shape : approveEntry.effects.take 19 =
    approveEntry.effects.take 14 ++ balanceChecks := by
  unfold approveEntry balanceChecks oldNames burnAccountPath
  with_unfolding_all rfl

/-- All four entered balance coordinates match the owner's spendable record.
The preceding key reads cannot shadow the balance fields or either input. -/
theorem approve_spendable_before (ctx : EvalContext) (env values outputs : EvalEnv)
    (state next : LedgerState) (owner : List Nat) (p q : Nat × Nat)
    (ownerAt : env.lookup "accountId" = some (.bytes 32 owner))
    (pAt : env.lookup "balanceC1" = some (.jubjubPoint p.1 p.2))
    (qAt : env.lookup "balanceC2" = some (.jubjubPoint q.1 q.2))
    (circuit : approveEntry.circuit.run ctx env = .ok values)
    (run : approveEntry.run ctx env state = .ok (outputs, next)) :
    spendableAt state owner = some (spendableCiphertext p.1 p.2 q.1 q.2) := by
  obtain ⟨_, legacy, v2, aligned, guarded⟩ := approve_operations
  obtain ⟨_, _, after, same, _, checks⟩ := entry_checks_from_run approveEntry 19
    legacy v2 aligned guarded (by with_unfolding_all rfl) ctx env outputs state next run
  cases Except.ok.inj (circuit.symm.trans same)
  rw [balance_checks_shape] at checks
  unfold runEffectsWithEnv at checks
  rw [List.foldlM_append] at checks
  obtain ⟨⟨middle, ledger⟩, before, tail⟩ := bind_ok checks
  change runEffectsWithEnv (mintEffectContext ctx) balanceChecks middle ledger = _ at tail
  have frame := fun name ok => reads_preserve name (mintEffectContext ctx) rfl rfl
    (approveEntry.effects.take 14) _ middle _ ledger ok before
  obtain ⟨rfl, retained⟩ := frame "accountId" (by with_unfolding_all rfl)
  have account := retained.trans ((input_unshadowed ctx _ _ _ "accountId" circuit
    (by simp [ownerAt])).trans ownerAt)
  have point {name : String} {v : Value} (input : env.lookup name = some v)
      (ok : (approveEntry.effects.take 14).all (readOnly name) = _root_.Bool.true) :
      middle.lookup name = some v :=
    (frame name ok).2.trans ((input_unshadowed ctx _ _ _ name circuit (by simp [input])).trans input)
  have unused := approve_read_fresh circuit oldNames (by with_unfolding_all rfl)
  have fresh : ∀ name ∈ oldNames, middle.lookup name = none := by
    intro name belongs
    have ok : (approveEntry.effects.take 14).all (readOnly name) = _root_.Bool.true := by
      simp only [oldNames, List.mem_cons, List.not_mem_nil, or_false] at belongs
      rcases belongs with rfl | rfl | rfl | rfl <;> with_unfolding_all rfl
    exact (frame name ok).2.trans (unused name belongs)
  unfold balanceChecks at tail
  obtain ⟨_, _, record, tail⟩ := next_input (by rfl) tail
  obtain ⟨entries, fields, added, root, selected, checked, rfl, rfl⟩ :=
    ConfidentialTokenBurn.read_record account record
  obtain ⟨coords, count, rfl, rfl⟩ := native_fields (names := oldNames) checked
  rcases coords with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | rest⟩⟩⟩⟩ <;> try contradiction
  obtain ⟨ha, tail⟩ := require_input tail
  obtain ⟨hb, tail⟩ := require_input tail
  obtain ⟨hc, tail⟩ := require_input tail
  obtain ⟨hd, _⟩ := require_input tail
  obtain ⟨ma, mb⟩ := matched_point (p := p) (x := a) (y := b) ha hb
    (point pAt (by with_unfolding_all rfl)) (fresh _ (by decide)) (fresh _ (by decide)) rfl rfl
  obtain ⟨mc, md⟩ := matched_point (p := q) (x := c) (y := d) hc hd
    (point qAt (by with_unfolding_all rfl)) (fresh _ (by decide)) (fresh _ (by decide)) rfl rfl
  subst a b c d
  change state.trees.lookup "balances" = _ at root
  simp [spendableAt, root, selected, spendableCiphertext]

private def balanceWrite : Effect :=
  .writeCompositePath "balances" (burnAccountPath 842 20)
    (.structure "OpenZeppelinPort.ConfidentialToken.SpendableCiphertext")
    [.mk .native (.ref "result.nextBalanceC1X"), .mk .native (.ref "result.nextBalanceC1Y"),
     .mk .native (.ref "result.nextBalanceC2X"), .mk .native (.ref "result.nextBalanceC2Y")]

private def priorWrites := approveEntry.effects.zipIdx.take 28

private theorem writes_shape : approveEntry.effects.zipIdx =
    priorWrites ++ [(balanceWrite, 28), (approveWrite, 29)] := by
  with_unfolding_all rfl

private theorem composite_action (ctx : EvalContext) (env : EvalEnv) (state : LedgerState)
    (name : String) (keys : List PathKey) (ty : Types.CompositeType) (fields : List LedgerFieldExpr) :
    (mint_semantics_helper% runGuardedEffectStep) (mintEffectContext ctx)
      env state (.writeCompositePath name keys ty fields) none =
      runEffectWithEnv (mintEffectContext ctx) (.writeCompositePath name keys ty fields)
        env state := by
  rw [(mint_semantics_helper% runGuardedEffectStep_unguarded)]
  mint_unfold_semantics runGuardedActiveEffect
  simp only [runEffectWithEnv, bind_pure_comp]
  rfl

private theorem last_writes (ctx : EvalContext) (env finalEnv : EvalEnv)
    (state next : LedgerState)
    (run : forIn [(balanceWrite, 28), (approveWrite, 29)] (env, state)
      (callerStep approveEntry (mintEffectContext ctx)) = .ok (finalEnv, next)) :
    ∃ middle ledger, runEffectWithEnv (mintEffectContext ctx) balanceWrite env state =
      .ok (middle, ledger) ∧ next.trees.lookup "balances" = ledger.trees.lookup "balances" := by
  rw [List.forIn_cons] at run
  obtain ⟨_, stepping, last⟩ := bind_ok run
  unfold callerStep at stepping
  obtain ⟨⟨middle, ledger⟩, first, yielded⟩ := bind_ok stepping
  cases yielded
  dsimp only at last
  rw [List.forIn_cons] at last
  obtain ⟨_, stepping, finish⟩ := bind_ok last
  unfold callerStep at stepping
  obtain ⟨⟨after, updated⟩, second, yielded⟩ := bind_ok stepping
  cases yielded
  cases finish
  change (mint_semantics_helper% runGuardedEffectStep) (mintEffectContext ctx)
    env state balanceWrite none = _ at first
  change (mint_semantics_helper% runGuardedEffectStep) (mintEffectContext ctx)
    middle ledger approveWrite none = _ at second
  unfold balanceWrite at first
  unfold approveWrite at second
  rw [composite_action] at first second
  exact ⟨middle, ledger, first, composite_write_other _ _ _ _ _ "escrow" "balances" _ _ _
    (by decide) second⟩

private def writtenNames := ["accountId", "result.nextBalanceC1X", "result.nextBalanceC1Y",
  "result.nextBalanceC2X", "result.nextBalanceC2Y"]

private theorem write_inputs : writtenNames.all (fun name =>
    priorWrites.all (fun i => keepsBinding name i.1 &&
      supportedGuard i.1 (callerGuard approveEntry i.2))) = _root_.Bool.true := by
  with_unfolding_all rfl

/-- Both guarded approval paths write the circuit's four new coordinates
under the original owner ID. The subsequent escrow write preserves them. -/
theorem approve_spendable_after (ctx : EvalContext) (env values outputs : EvalEnv)
    (state next : LedgerState) (owner : List Nat) (p q : Nat × Nat)
    (ownerAt : env.lookup "accountId" = some (.bytes 32 owner))
    (x1 : values.lookup "result.nextBalanceC1X" = some (.native p.1))
    (y1 : values.lookup "result.nextBalanceC1Y" = some (.native p.2))
    (x2 : values.lookup "result.nextBalanceC2X" = some (.native q.1))
    (y2 : values.lookup "result.nextBalanceC2Y" = some (.native q.2))
    (circuit : approveEntry.circuit.run ctx env = .ok values)
    (run : approveEntry.run ctx env state = .ok (outputs, next)) :
    spendableAt next owner = some (spendableCiphertext p.1 p.2 q.1 q.2) := by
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
  rw [writes_shape] at loop
  obtain ⟨⟨before, input⟩, first, suffix⟩ := cut_loop approveEntry _ priorWrites _ _ _ loop
  have kept (name : String) (listed : name ∈ writtenNames) {v : Value}
      (found : (values ++ env).lookup name = some v) : before.lookup name = some v :=
    loop_keeps approveEntry (mintEffectContext ctx) name v priorWrites
      (values ++ env, ConfidentialTokenBurn.initial state) (before, input)
      (List.all_eq_true.mp write_inputs _ listed) found first
  have projected (name : String) (listed : name ∈ writtenNames) {v : Value}
      (found : values.lookup name = some v) : before.lookup name = some v :=
    kept name listed (by simp [List.lookup_append, found])
  have address := kept _ (by decide) ((input_unshadowed ctx _ _ _ "accountId" circuit
    (by simp [ownerAt])).trans ownerAt)
  obtain ⟨middle, ledger, balance, same⟩ := last_writes _ _ _ _ _ suffix
  unfold balanceWrite burnAccountPath at balance
  obtain ⟨selected, path⟩ := write_path_of_success _ _ _ _ _ _ _ _ _ balance
  have key := sender_path _ _ _ owner selected address path
  subst selected
  obtain ⟨_, entries, _, written⟩ := four_field_write _ before middle input ledger
    "balances" _ _ (.bytes 32 owner)
    "result.nextBalanceC1X" "result.nextBalanceC1Y" "result.nextBalanceC2X" "result.nextBalanceC2Y"
    p.1 p.2 q.1 q.2 path (projected _ (by decide) x1) (projected _ (by decide) y1)
    (projected _ (by decide) x2) (projected _ (by decide) y2) balance
  unfold spendableAt spendableCiphertext
  rw [same, written]
  change (updateAssoc (.bytes 32 owner) _ entries).lookup (.bytes 32 owner) = _
  have self : (Value.bytes 32 owner == Value.bytes 32 owner) = _root_.Bool.true := by
    change (32 == 32 && owner == owner) = _root_.Bool.true
    simp
  rw [updateAssoc, List.lookup_cons, self]

end OpenZeppelinPort.ConfidentialTokenApprove
