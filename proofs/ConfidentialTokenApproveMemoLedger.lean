import proofs.ConfidentialTokenApproveLedger

namespace OpenZeppelinPort.ConfidentialTokenApprove

open Noctium ConfidentialTokenMintSupply MintTrace
open ConfidentialTokenBurnFrom ConfidentialTokenOutputFrame

/-- The last three fields of the selected escrow record encode an ephemeral
point and the masked amount. Eight ciphertext fields precede the memo. -/
def OwnerMemo (state : LedgerState) (owner spender : List Nat)
    (ephemeral : Nat × Nat) (amount : Nat) : Prop :=
  ∃ owners spenders, ∃ front : List Value,
    state.trees.lookup "escrow" = some (.map owners) ∧
    owners.lookup (.bytes 32 owner) = some (.map spenders) ∧
    spenders.lookup (.bytes 32 spender) = some (.composite
      (.structure "OpenZeppelinPort.ConfidentialToken.EscrowEntry")
      (front ++ [.native ephemeral.1, .native ephemeral.2, .native amount])) ∧
    front.length = 8

def escrowFront : Effect → List LedgerFieldExpr
  | .writeCompositePath _ _ _ fields => fields.take 8
  | _ => []

def ownerMemoFields : List LedgerFieldExpr :=
  [.mk .native (.ref "result.ownerMemoEphemeralX"),
   .mk .native (.ref "result.ownerMemoEphemeralY"),
   .mk .native (.ref "result.ownerMemoAmount")]

/-- Approval and delegated burn write different ciphertexts but share the
same memo suffix. A successful write determines all three memo fields. -/
theorem write_owner_memo (ctx : EvalContext) (env env' : EvalEnv)
    (state next : LedgerState) (owner spender : List Nat) (ephemeral : Nat × Nat)
    (amount : Nat) (keys : List PathKey) (front : List LedgerFieldExpr)
    (size : front.length = 8)
    (selected : ∀ path, (mint_semantics_helper% evaluatePath) ctx env keys = .ok path →
      path = [.bytes 32 owner, .bytes 32 spender])
    (x : env.lookup "result.ownerMemoEphemeralX" = some (.native ephemeral.1))
    (y : env.lookup "result.ownerMemoEphemeralY" = some (.native ephemeral.2))
    (amountAt : env.lookup "result.ownerMemoAmount" = some (.native amount))
    (run : runEffectWithEnv ctx (.writeCompositePath "escrow" keys
      (.structure "OpenZeppelinPort.ConfidentialToken.EscrowEntry")
      (front ++ ownerMemoFields)) env state = .ok (env', next)) :
    OwnerMemo next owner spender ephemeral amount := by
  dsimp only [runEffectWithEnv] at run
  mint_peel_success run
  rename_i path evaluated
  rw [selected path evaluated] at run
  mint_peel_success run
  rename_i leaves fields
  rw [List.mapM_append] at fields
  obtain ⟨prefixValues, evaluatedPrefix, rest⟩ := bind_ok fields
  obtain ⟨memo, evaluatedMemo, complete⟩ := bind_ok rest
  cases complete
  unfold ownerMemoFields at evaluatedMemo
  obtain ⟨_, rfl, tail⟩ := mint_native_cons _ _ _ _ _ _ x evaluatedMemo
  obtain ⟨_, rfl, last⟩ := mint_native_cons _ _ _ _ _ _ y tail
  obtain ⟨_, rfl, doneEval⟩ := mint_native_cons _ _ _ _ _ _ amountAt last
  cases doneEval
  split at run <;> try contradiction
  split at run <;> try contradiction
  rename_i updated written
  obtain ⟨owners, spenders, rfl, ownerLookup, escrowLookup⟩ := written_escrow written
  cases run
  exact ⟨owners, spenders, prefixValues, List.lookup_cons_self, ownerLookup,
    escrowLookup, (field_count evaluatedPrefix).trans size⟩

private def memoNames := ["accountId", "spender", "result.ownerMemoEphemeralX",
  "result.ownerMemoEphemeralY", "result.ownerMemoAmount"]

private theorem memo_prefix_shape : memoNames.all (fun name =>
    beforeEscrow.all (fun i => keepsBinding name i.1 &&
      supportedGuard i.1 (callerGuard approveEntry i.2))) = _root_.Bool.true := by
  with_unfolding_all rfl

/-- Both initial and replacement approvals record the circuit's memo at
the original owner and spender path, after the guarded escrow effects. -/
theorem approve_written_memo (ctx : EvalContext) (env values outputs : EvalEnv)
    (state next : LedgerState) (owner spender : List Nat) (ephemeral : Nat × Nat) (amount : Nat)
    (ownerAt : env.lookup "accountId" = some (.bytes 32 owner))
    (spenderAt : env.lookup "spender" = some (.bytes 32 spender))
    (x : values.lookup "result.ownerMemoEphemeralX" = some (.native ephemeral.1))
    (y : values.lookup "result.ownerMemoEphemeralY" = some (.native ephemeral.2))
    (amountAt : values.lookup "result.ownerMemoAmount" = some (.native amount))
    (circuit : approveEntry.circuit.run ctx env = .ok values)
    (run : approveEntry.run ctx env state = .ok (outputs, next)) :
    OwnerMemo next owner spender ephemeral amount := by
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
  have kept (name : String) (listed : name ∈ memoNames) {v : Value}
      (found : (values ++ env).lookup name = some v) : before.lookup name = some v :=
    loop_keeps approveEntry (mintEffectContext ctx) name v beforeEscrow
      (values ++ env, ConfidentialTokenBurn.initial state) (before, input)
      (List.all_eq_true.mp memo_prefix_shape _ listed) found first
  have projected (name : String) (listed : name ∈ memoNames) {v : Value}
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
  exact write_owner_memo _ before _ input _ owner spender ephemeral amount
    approvalPath (escrowFront approveWrite) rfl
    (fun _ path => approval_path_eval (kept _ (by decide) ownerRead)
      (kept _ (by decide) spenderRead) path)
    (projected _ (by decide) x) (projected _ (by decide) y)
    (projected _ (by decide) amountAt) active

end OpenZeppelinPort.ConfidentialTokenApprove
