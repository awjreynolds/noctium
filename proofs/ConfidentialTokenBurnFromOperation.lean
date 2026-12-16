import proofs.ConfidentialTokenBurnFromCaller
import proofs.ConfidentialTokenBurnFromKey
import proofs.ConfidentialTokenBurnFromProjection

namespace OpenZeppelinPort.ConfidentialTokenBurnFrom

open Noctium ConfidentialTokenMintSupply MintTrace
open ConfidentialTokenMintNativeMeaning (ValidDigest)

/-- The account and encryption witnesses have distinct roles. The former
hashes to the caller. The latter derives the key registered at that same ID.
No uniqueness or secrecy property of either witness is assumed. -/
def SpenderBinding (ctx : EvalContext) (env outputs : EvalEnv) (state : LedgerState)
    (spender : List Nat) : Prop :=
  ∃ secret scalar, ∃ key : Nat × Nat, ∃ entries,
    env.lookup "spenderId" = some (.bytes 32 spender) ∧
    env.lookup "$helper9" = some (.bytes 32 secret) ∧
    ValidDigest spender ∧ ValidDigest secret ∧
    ctx.persistentHash32 secret = .ok spender ∧
    (encryptionScalarExpr "$helper11").eval ctx env = .ok scalar ∧
    ctx.jubjub.mulGenerator scalar = .ok key ∧
    state.trees.lookup "encryptionKeys" = some (.map entries) ∧
    entries.lookup (.bytes 32 spender) = some (.composite
      (.structure "OpenZeppelinPort.ConfidentialToken.JubjubKey")
      [.native key.1, .native key.2]) ∧
    outputs.lookup "caller" = some (.bytes 32 spender)

private theorem circuit_success {ctx : EvalContext} {env outputs : EvalEnv}
    {state next : LedgerState}
    (run : burnFromEntry.run ctx env state = .ok (outputs, next)) :
    ∃ values, burnFromEntry.circuit.run ctx env = .ok values := by
  unfold Entrypoint.run at run
  cases disclosure : Disclosure.entrypoint burnFromEntry with
  | error diagnostic => rw [disclosure] at run; contradiction
  | ok accepted =>
    cases accepted
    rw [disclosure] at run
    simp only [Bind.bind, Except.bind] at run
    obtain ⟨values, circuit, _⟩ := bind_ok run
    exact ⟨values, circuit⟩

theorem burnFrom_spender_binding (ctx : EvalContext) (env outputs : EvalEnv)
    (state next : LedgerState)
    (run : burnFromEntry.run ctx env state = .ok (outputs, next)) :
    ∃ spender, SpenderBinding ctx env outputs state spender := by
  obtain ⟨values, circuit⟩ := circuit_success run
  obtain ⟨spender, secret, idAt, secretAt, hashed, valid, canonical⟩ :=
    burnFrom_account_hash ctx env values circuit
  obtain ⟨scalar, key, derived, generated, x, y⟩ :=
    burnFrom_encryption_key ctx env values circuit
  obtain ⟨entries, keys, registered⟩ :=
    burnFrom_checked_key ctx env outputs values state next spender key idAt circuit x y run
  exact ⟨spender, secret, scalar, key, entries, idAt, secretAt, valid, canonical, hashed,
    derived, generated, keys, registered,
    burnFrom_returns_spender ctx env outputs state next spender idAt run⟩

/-- The binding and supply decrease refer to the same entry run. This
statement does not yet identify the plaintext in the two escrow records. -/
theorem burnFrom_bound_supply (ctx : EvalContext) (env outputs : EvalEnv)
    (state next : LedgerState) (supply value : Nat)
    (modulus : ctx.modulus = Field.modulus)
    (supplyCell : state.cells.lookup "totalSupply" = some (.uint uint128Max supply))
    (amount : env.lookup "value" = some (.uint uint128Max value))
    (supplyBound : supply ≤ uint128Max) (valueBound : value ≤ uint128Max)
    (run : burnFromEntry.run ctx env state = .ok (outputs, next)) :
    ∃ spender, SpenderBinding ctx env outputs state spender ∧ value ≤ supply ∧
      next.cells.lookup "totalSupply" = some (.uint uint128Max (supply - value)) ∧
      next.cells = updateAssoc "totalSupply" (.uint uint128Max (supply - value)) state.cells := by
  obtain ⟨spender, binding⟩ := burnFrom_spender_binding ctx env outputs state next run
  exact ⟨spender, binding, burnFrom_decreases_supply ctx env outputs state next
    supply value modulus supplyCell amount supplyBound valueBound run⟩

theorem wrong_account_no_successor (ctx : EvalContext) (env : EvalEnv) (state : LedgerState)
    (spender secret : List Nat) (idAt : env.lookup "spenderId" = some (.bytes 32 spender))
    (secretAt : env.lookup "$helper9" = some (.bytes 32 secret))
    (different : ctx.persistentHash32 secret ≠ .ok spender) :
    ¬ ∃ outputs next, burnFromEntry.run ctx env state = .ok (outputs, next) := by
  rintro ⟨outputs, next, run⟩
  obtain ⟨actual, supplied, _, _, _, id, source, _, _, hashed, _⟩ :=
    burnFrom_spender_binding ctx env outputs state next run
  cases Option.some.inj (id.symm.trans idAt)
  cases Option.some.inj (source.symm.trans secretAt)
  exact different hashed

theorem wrong_key_no_successor (ctx : EvalContext) (env : EvalEnv) (state : LedgerState)
    (spender : List Nat) (scalar : Nat) (key : Nat × Nat)
    (idAt : env.lookup "spenderId" = some (.bytes 32 spender))
    (derived : (encryptionScalarExpr "$helper11").eval ctx env = .ok scalar)
    (generated : ctx.jubjub.mulGenerator scalar = .ok key)
    (mismatch : ¬ ∃ entries, state.trees.lookup "encryptionKeys" = some (.map entries) ∧
      entries.lookup (.bytes 32 spender) = some (.composite
        (.structure "OpenZeppelinPort.ConfidentialToken.JubjubKey") [.native key.1, .native key.2])) :
    ¬ ∃ outputs next, burnFromEntry.run ctx env state = .ok (outputs, next) := by
  rintro ⟨outputs, next, run⟩
  obtain ⟨actual, _, s, pk, entries, id, _, _, _, _, derivation, point, root, stored, _⟩ :=
    burnFrom_spender_binding ctx env outputs state next run
  cases Option.some.inj (id.symm.trans idAt)
  cases Except.ok.inj (derivation.symm.trans derived)
  cases Except.ok.inj (point.symm.trans generated)
  exact mismatch ⟨entries, root, stored⟩

end OpenZeppelinPort.ConfidentialTokenBurnFrom
