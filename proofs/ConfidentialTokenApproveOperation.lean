import proofs.ConfidentialTokenApproveKeys
import proofs.ConfidentialTokenApproveLedger
import proofs.ConfidentialTokenApproveOutputs

namespace OpenZeppelinPort.ConfidentialTokenApprove

open Noctium ConfidentialTokenMintSupply MintTrace
open ConfidentialTokenTransferConservation.TransferTrace
open ConfidentialTokenBurnFrom

def OwnerRegistration (ctx : EvalContext) (state : LedgerState) (owner : List Nat)
    (secret : Nat) : Prop :=
  ∃ entries pk, state.trees.lookup "encryptionKeys" = some (.map entries) ∧
    entries.lookup (.bytes 32 owner) = some (.composite
      (.structure "OpenZeppelinPort.ConfidentialToken.JubjubKey")
      [.native pk.1, .native pk.2]) ∧ ctx.jubjub.mulGenerator secret = .ok pk

/-- A successful approval, including replacement, writes the requested
UInt128 amount under both registered keys at the input account pair.
The trace supplies a matching owner scalar. The spender need not participate
in approval, so its decryption is stated for every matching secret. -/
theorem approve_establishes_agreement {G : Type} {ctx : EvalContext}
    (model : MintJubjubModel ctx G) (env outputs : EvalEnv) (state next : LedgerState)
    (run : approveEntry.run ctx env state = .ok (outputs, next)) :
    ∃ owner spender value ownerPk spenderPk ownerSecret s1 s2 o1 o2 entries,
      env.lookup "accountId" = some (.bytes 32 owner) ∧
      env.lookup "spender" = some (.bytes 32 spender) ∧
      env.lookup "value" = some (.uint uint128Max value) ∧ value ≤ uint128Max ∧
      state.trees.lookup "encryptionKeys" = some (.map entries) ∧
      entries.lookup (.bytes 32 owner) = some (.composite
        (.structure "OpenZeppelinPort.ConfidentialToken.JubjubKey")
        [.native ownerPk.1, .native ownerPk.2]) ∧
      entries.lookup (.bytes 32 spender) = some (.composite
        (.structure "OpenZeppelinPort.ConfidentialToken.JubjubKey")
        [.native spenderPk.1, .native spenderPk.2]) ∧
      ownerSecret < Jubjub.scalarOrder ∧ ctx.jubjub.mulGenerator ownerSecret = .ok ownerPk ∧
      model.point ownerPk = model.encode ownerSecret ∧
      (∃ finalEnv, extend ctx approvalSteps env = .ok finalEnv ∧
        finalEnv.lookup "$helper14" = some (.jubjubScalar ownerSecret)) ∧
      SpenderEscrow next owner spender s1 s2 ∧ OwnerEscrow next owner spender o1 o2 ∧
      model.decrypt ownerSecret o1 o2 = model.encode value ∧
      (∀ secret, model.point ownerPk = model.encode secret →
        model.decrypt secret o1 o2 = model.encode value) ∧
      (∀ secret, model.point spenderPk = model.encode secret →
        model.decrypt secret s1 s2 = model.encode value) := by
  obtain ⟨values, _, _, circuit, _⟩ := approve_checks_from_run ctx env outputs state next run
  obtain ⟨owner, spender, ownerAt, spenderAt⟩ := approval_ids circuit
  obtain ⟨finalEnv, trace⟩ := approval_trace circuit
  obtain ⟨value, pk, other, s1, s2, o1, o2, request, bound, otherAt, pkAt, a, b, c, d,
    spent, owned⟩ := approval_encrypts_value model env finalEnv trace
  obtain ⟨computed, scalar, stored, secretAt, small, generated, matchesKey⟩ :=
    approval_owner_key_exists model env finalEnv trace
  have same : computed = pk := by
    have pair := Value.jubjubPoint.inj (Option.some.inj (stored.symm.trans pkAt))
    exact Prod.ext pair.1 pair.2
  subst computed
  obtain ⟨x, y, sx1, sy1, sx2, sy2, ox1, oy1, ox2, oy2⟩ :=
    approval_coordinates pk s1 s2 o1 o2 circuit trace pkAt a b c d
  obtain ⟨entries, keys, first, second⟩ := approve_registered_keys ctx env outputs values
    state next owner spender pk other ownerAt spenderAt otherAt x y circuit run
  obtain ⟨s, o⟩ := approve_written_escrow ctx env values outputs state next owner spender
    s1 s2 o1 o2 ownerAt spenderAt sx1 sy1 sx2 sy2 ox1 oy1 ox2 oy2 circuit run
  exact ⟨owner, spender, value, pk, other, scalar, s1, s2, o1, o2, entries, ownerAt, spenderAt,
    request, bound, keys, first, second, small, generated, matchesKey,
    ⟨finalEnv, trace, secretAt⟩, s, o,
    owned scalar matchesKey, owned, spent⟩

end OpenZeppelinPort.ConfidentialTokenApprove
