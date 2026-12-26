import proofs.ConfidentialTokenBurnProgram

namespace OpenZeppelinPort.ConfidentialTokenBurn.NativeProgram

open Noctium Verification NativeRelation
open ConfidentialTokenTransferConservation (TransferJubjubModel)
open OpenZeppelinPort.ConfidentialTokenBurnFrom.Relation (Step sharedRows)
open ConfidentialTokenMintNativeMeaning (Witness impactFields impactSkip)
open ConfidentialTokenMintImpactGroups (concreteGroups)
open ConfidentialTokenMintImpactMachine
open Settlement (Accounts Frame)

variable {ctx : EvalContext} {hash : Hash} {w : Witness} {G : Type}
  {steps : List Step} {streams : InputStreams} {bytes : ArtifactBytes.Bytes}

theorem matched (checked : check bytes = Bool.true) (decoded : Circuit.decodeBytes bytes = .ok steps) :
    Layout steps := by
  obtain ⟨actual, parsed, proof⟩ := check_sound checked
  have same := Except.ok.inj (decoded.symm.trans parsed)
  exact same.symm ▸ proof

/-- One decoded program and one satisfying assignment fix the caller, the
two input streams, every Impact group, the spendable debit and the public debit. -/
theorem checked_burn (model : TransferJubjubModel ctx G)
    (checked : check bytes = Bool.true) (decoded : Circuit.decodeBytes bytes = .ok steps)
    (sat : ConfidentialTokenBurnFrom.FullCircuit.Satisfies ctx hash steps w streams) :
    let account := w.digest "%v69"
    let v := ReadCircuit.stored w.native
    let sk := (w.exponent "%v135").val
    let n := (w.native "%input_$helper14").val
    let cost := (w.native "%input_value").val
    ctx.persistentHash32 (Circuit.identity.bytes w) = .ok account ∧
    streams.privateValues.map Fin.val = Circuit.privateTape cost (Circuit.identity.bytes w)
      (Circuit.secret.bytes w) (Circuit.seed.bytes w) n ∧
    streams.publicValues = ReadCircuit.publicTape account (ReadCircuit.supplied w.native)
      (w.native "%input_oldSupply") ∧
    (sharedRows steps).filterMap (impactFields w.native) =
      (Circuit.operations w.native account).flatMap concreteGroups ∧
    (sharedRows steps).filterMap (impactSkip w.native) = List.replicate 34 none ∧
    w.point "%v136" ≠ (0, 1) ∧ (w.exponent "%v204").val ≠ 0 ∧
    model.base.point (v.kx.val, v.ky.val) = model.base.encode sk ∧
    cost ≤ n ∧ cost ≤ (w.native "%input_oldSupply").val ∧
    model.base.decrypt sk (v.a.val, v.b.val) (v.c.val, v.d.val) = model.base.encode n ∧
    model.base.decrypt sk (Balance.next1 w) (Balance.next2 w) = model.base.encode (n - cost) ∧
    (w.native "%v252").val = (w.native "%input_oldSupply").val - cost := by
  obtain ⟨_, _, caller, guards, full, _, opening, balance⟩ := matched checked decoded
  obtain ⟨hashed, _, key⟩ := NativeCaller.binds_identity caller sat
  obtain ⟨groups, skips, pub, _⟩ := Circuit.transcript full sat key
  obtain ⟨_, pk, randomizer⟩ := Guards.key_nonidentity_randomizer_nonzero guards sat
  exact ⟨hashed, Circuit.ordered full sat, pub, groups, skips, pk, randomizer,
    Balance.stored_debit model full opening balance sat⟩

theorem checked_execution {r : Frame} {keys balances : Accounts}
    (checked : check bytes = Bool.true) (decoded : Circuit.decodeBytes bytes = .ok steps)
    (sat : ConfidentialTokenBurnFrom.FullCircuit.Satisfies ctx hash steps w streams)
    (root : r.keys = .map keys) (reads : List Cell) (final : Machine) :
    let account := w.digest "%v69"
    let v := ReadCircuit.stored w.native
    Reads.run ctx (ReadCircuit.prepare w.native account)
      (Settlement.start r balances (w.native "%input_oldSupply") reads) = some final ↔
      Reads.Ready r keys balances account v.keyFields v.balance ∧
      final = Settlement.start r (Settlement.replace balances account (ReadCircuit.successor w.native))
        (w.native "%v252") (Reads.trace reads account v.keyFields v.balance ++
          [.scalar (NativeState.sized 16 (w.native "%input_oldSupply"))]) := by
  obtain ⟨_, _, caller, _, full, _⟩ := matched checked decoded
  obtain ⟨_, ⟨size, bounded⟩, _⟩ := NativeCaller.binds_identity caller sat
  have valid : byteKey (w.digest "%v69") = Bool.true := by
    simpa [byteKey, size, List.all_eq_true] using bounded
  obtain ⟨inputs, writes⟩ := Circuit.projections full sat
  exact ReadCircuit.execute_iff inputs writes sat.modulus root valid reads final

end OpenZeppelinPort.ConfidentialTokenBurn.NativeProgram
