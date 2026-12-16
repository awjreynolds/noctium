import proofs.ConfidentialTokenBurnFromOwnerDebit
import proofs.ConfidentialTokenBurnFromOwnerKey
import proofs.ConfidentialTokenBurnFromRead
import proofs.ConfidentialTokenBurnFromWrite

namespace OpenZeppelinPort.ConfidentialTokenBurnFrom

open Noctium ConfidentialTokenMintSupply MintTrace
open ConfidentialTokenTransferConservation
open ConfidentialTokenOutputFrame (input_unshadowed)

/-- The subtraction trace evaluates the owner address from the original
environment before adding its first helper binding. -/
theorem burnFrom_owner_input (ctx : EvalContext) (env values : EvalEnv)
    (circuit : burnFromEntry.circuit.run ctx env = .ok values) :
    ∃ owner, env.lookup "fromAddress" = some (.bytes 32 owner) ∧
      ConfidentialTokenMintNativeMeaning.ValidDigest owner := by
  obtain ⟨_, _, _, _, _, _, _, steps, _⟩ := burnFrom_witness_limit ctx env values circuit
  have start : limitSteps = ⟨"$helper0", .bytes 32, .ref "fromAddress"⟩ ::
      limitSteps.drop 1 := by with_unfolding_all rfl
  rw [start] at steps
  obtain ⟨owner, fetched, _⟩ := extendCons steps
  exact ⟨owner, bytes_read fetched⟩

theorem write_action (ctx : EvalContext) (env : EvalEnv) (state : LedgerState) :
    (mint_semantics_helper% runGuardedEffectStep) (mintEffectContext ctx)
      env state burnFromWrite none =
      runEffectWithEnv (mintEffectContext ctx) burnFromWrite env state := by
  rw [(mint_semantics_helper% runGuardedEffectStep_unguarded)]
  mint_unfold_semantics runGuardedActiveEffect
  simp only [burnFromWrite, runEffectWithEnv, bind_pure_comp]
  rfl

theorem burnFrom_effects (ctx : EvalContext) (env values outputs : EvalEnv)
    (state next : LedgerState)
    (circuit : burnFromEntry.circuit.run ctx env = .ok values)
    (run : burnFromEntry.run ctx env state = .ok (outputs, next)) :
    ∃ finalEnv, runEffectsWithGuardsAndEnv (mintEffectContext ctx)
      burnFromEntry.effects burnFromEntry.effectGuards (values ++ env)
      (ConfidentialTokenBurn.initial state) = .ok (finalEnv, next) := by
    unfold Entrypoint.run at run
    cases disclosure : Disclosure.entrypoint burnFromEntry with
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
      rw [burnFrom_operations.2.1, burnFrom_operations.2.2.1] at effects
      exact ⟨_, effects⟩

/-- The coordinates of both ciphertexts in the final tree come from the circuit itself.
The separately appended caller return cannot supply any of these fields. -/
theorem burnFrom_written_escrow (ctx : EvalContext) (env values outputs : EvalEnv)
    (state next : LedgerState) (owner spender : List Nat) (one two : Nat × Nat)
    (ownerAt : env.lookup "fromAddress" = some (.bytes 32 owner))
    (spenderAt : env.lookup "spenderId" = some (.bytes 32 spender))
    (x1 : values.lookup "result.nextSpenderC1X" = some (.native one.1))
    (y1 : values.lookup "result.nextSpenderC1Y" = some (.native one.2))
    (x2 : values.lookup "result.nextSpenderC2X" = some (.native two.1))
    (y2 : values.lookup "result.nextSpenderC2Y" = some (.native two.2))
    (circuit : burnFromEntry.circuit.run ctx env = .ok values)
    (run : burnFromEntry.run ctx env state = .ok (outputs, next)) :
    SpenderEscrow next owner spender one two ∧
    ∀ first second : Nat × Nat,
      values.lookup "result.nextOwnerC1X" = some (.native first.1) →
      values.lookup "result.nextOwnerC1Y" = some (.native first.2) →
      values.lookup "result.nextOwnerC2X" = some (.native second.1) →
      values.lookup "result.nextOwnerC2Y" = some (.native second.2) →
      OwnerEscrow next owner spender first second := by
  have evaluated := burnFrom_effects ctx env values outputs state next circuit run
  obtain ⟨finalEnv, effects⟩ := evaluated
  obtain ⟨before, input, after, updated, kept, step, trees⟩ :=
    burnFrom_write_frame _ _ _ _ _ _ burnFrom_write_shape effects
  rw [write_action] at step
  have ownerRead := (input_unshadowed ctx _ _ _ "fromAddress" circuit
    (by simp [ownerAt])).trans ownerAt
  have spenderRead := (input_unshadowed ctx _ _ _ "spenderId" circuit
    (by simp [spenderAt])).trans spenderAt
  have preserved (name : String) (listed : name ∈ escrowWriteNames) {v : Value}
      (found : values.lookup name = some v) : before.lookup name = some v :=
    kept name listed v (by simp [List.lookup_append, found])
  obtain ⟨spent, owned⟩ := burnFrom_write_escrow _ before after input updated owner spender one two
    (kept _ (by decide) _ ownerRead) (kept _ (by decide) _ spenderRead)
    (preserved _ (by decide) x1) (preserved _ (by decide) y1)
    (preserved _ (by decide) x2) (preserved _ (by decide) y2) step
  unfold SpenderEscrow OwnerEscrow
  rw [trees]
  refine ⟨spent, ?_⟩
  intro first second a b c d
  exact owned first second (preserved _ (by decide) a) (preserved _ (by decide) b)
    (preserved _ (by decide) c) (preserved _ (by decide) d)

/-- A missing or mismatched spender record rules out a successful entry,
even if the supplied points would satisfy the circuit in isolation. -/
theorem wrong_escrow_no_successor (ctx : EvalContext) (env : EvalEnv) (state : LedgerState)
    (owner spender : List Nat) (one two : Nat × Nat)
    (ownerAt : env.lookup "fromAddress" = some (.bytes 32 owner))
    (spenderAt : env.lookup "spenderId" = some (.bytes 32 spender))
    (oneAt : env.lookup "spenderC1" = some (.jubjubPoint one.1 one.2))
    (twoAt : env.lookup "spenderC2" = some (.jubjubPoint two.1 two.2))
    (mismatch : ¬ SpenderEscrow state owner spender one two) :
    ¬ ∃ outputs next, burnFromEntry.run ctx env state = .ok (outputs, next) := by
  rintro ⟨outputs, next, run⟩
  exact mismatch (burnFrom_checked_escrow ctx env outputs state next owner spender one two
    ownerAt spenderAt oneAt twoAt run)

/-- The registered owner's ciphertext loses the same encoded value for any
secret matching the key. The two copies agree afterwards exactly when they
agreed beforehand. The burn does not establish their initial agreement. -/
def OwnerDebit {G : Type} {ctx : EvalContext} (model : TransferJubjubModel ctx G)
    (env : EvalEnv) (state next : LedgerState) (owner spender : List Nat)
    (amount value : Nat) : Prop :=
  ∃ key old1 old2 next1 next2 : Nat × Nat, ∃ entries,
    env.lookup "ownerPk" = some (.jubjubPoint key.1 key.2) ∧
    state.trees.lookup "encryptionKeys" = some (.map entries) ∧
    entries.lookup (.bytes 32 owner) = some (.composite
      (.structure "OpenZeppelinPort.ConfidentialToken.JubjubKey")
      [.native key.1, .native key.2]) ∧
    OwnerEscrow state owner spender old1 old2 ∧
    OwnerEscrow next owner spender next1 next2 ∧
    ∀ secret, model.base.point key = model.base.encode secret →
      model.base.decrypt secret next1 next2 = model.base.group.add
        (model.base.decrypt secret old1 old2) (model.base.group.neg (model.base.encode value)) ∧
      (model.base.decrypt secret next1 next2 = model.base.encode (amount - value) ↔
       model.base.decrypt secret old1 old2 = model.base.encode amount)

theorem owner_agreement_iff {G : Type} {ctx : EvalContext}
    (model : TransferJubjubModel ctx G) {amount value : Nat} {before after : G}
    (enough : value ≤ amount)
    (delta : after = model.base.group.add before (model.base.group.neg (model.base.encode value))) :
    after = model.base.encode (amount - value) ↔ before = model.base.encode amount := by
  rw [delta, model.base.group.decrypt_eq]
  unfold MintJubjubModel.encode
  rw [← model.base.group.add_scale, Nat.sub_add_cancel enough]

/-- The same owner and registered spender select both records. Under the
group model the spender's decryption changes by exactly the public supply
decrease. No entering escrow amount, key or ciphertext is assumed. -/
theorem burnFrom_escrow_debit_matches_supply {G : Type} {ctx : EvalContext}
    (model : TransferJubjubModel ctx G) (env outputs : EvalEnv) (state next : LedgerState)
    (supply : Nat) (modulus : ctx.modulus = Field.modulus)
    (supplyCell : state.cells.lookup "totalSupply" = some (.uint uint128Max supply))
    (supplyBound : supply ≤ uint128Max)
    (run : burnFromEntry.run ctx env state = .ok (outputs, next)) :
    ∃ owner spender amount value scalar old1 old2 next1 next2,
      env.lookup "fromAddress" = some (.bytes 32 owner) ∧
      ConfidentialTokenMintNativeMeaning.ValidDigest owner ∧
      SpenderBinding ctx env outputs state spender ∧
      env.lookup "value" = some (.uint uint128Max value) ∧
      env.lookup "$helper18" = some (.uint (2 ^ 248 - 1) amount) ∧
      value ≤ amount ∧ amount ≤ uint128Max ∧ value ≤ supply ∧
      (encryptionScalarExpr "$helper11").eval ctx env = .ok scalar ∧
      scalar < Jubjub.scalarOrder ∧
      SpenderEscrow state owner spender old1 old2 ∧
      SpenderEscrow next owner spender next1 next2 ∧
      model.base.decrypt scalar old1 old2 = model.base.encode amount ∧
      model.base.decrypt scalar next1 next2 = model.base.encode (amount - value) ∧
      next.cells.lookup "totalSupply" = some (.uint uint128Max (supply - value)) ∧
      amount - (amount - value) = supply - (supply - value) ∧
      OwnerDebit model env state next owner spender amount value := by
  obtain ⟨values, circuit⟩ := circuit_success run
  obtain ⟨owner, ownerAt, valid⟩ := burnFrom_owner_input ctx env values circuit
  obtain ⟨amount, value, scalar, one, two, after1, after2, request, witnessAt, enough,
    bound, small, derived, oneAt, twoAt, x1, y1, x2, y2, opened, remaining⟩ :=
    burnFrom_circuit_debit model env values circuit
  obtain ⟨spender, binding, available, written, _⟩ := burnFrom_bound_supply ctx env outputs
    state next supply value modulus supplyCell request supplyBound (Nat.le_trans enough bound) run
  have spenderAt : env.lookup "spenderId" = some (.bytes 32 spender) := by
    obtain ⟨_, _, _, _, found, _⟩ := binding
    exact found
  obtain ⟨spenderWritten, ownerWritten⟩ :=
    burnFrom_written_escrow ctx env values outputs state next owner spender after1 after2
      ownerAt spenderAt x1 y1 x2 y2 circuit run
  refine ⟨owner, spender, amount, value, scalar, one, two, after1, after2, ownerAt, valid,
    binding, request, witnessAt, enough, bound, available, derived, small,
    burnFrom_checked_escrow ctx env outputs state next owner spender one two
      ownerAt spenderAt oneAt twoAt run,
    spenderWritten, opened, remaining, written, by omega, ?_⟩
  obtain ⟨_, _, finalEnv, _, _, _, _, trace, _⟩ := burnFrom_witness_limit ctx env values circuit
  obtain ⟨key, old1, old2, new1, new2, pk, c1, c2, n1, n2, changeOwner⟩ :=
    burnFrom_owner_delta model env finalEnv value trace request (Nat.le_trans enough bound)
  obtain ⟨entries, keys, registered⟩ :=
    burnFrom_registered_owner_key ctx env outputs state next owner key ownerAt pk run
  obtain ⟨a, b, c, d⟩ :=
    burnFrom_owner_outputs ctx env values finalEnv new1 new2 circuit trace n1 n2
  refine ⟨key, old1, old2, new1, new2, entries, pk, keys, registered,
    burnFrom_checked_owner_escrow ctx env outputs state next owner spender old1 old2
      ownerAt spenderAt c1 c2 run, ownerWritten new1 new2 a b c d, ?_⟩
  intro secret matchesKey
  have delta := changeOwner secret matchesKey
  exact ⟨delta, owner_agreement_iff model enough delta⟩

end OpenZeppelinPort.ConfidentialTokenBurnFrom
