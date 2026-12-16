import Noctium.Verification.UInt128ReadBound
import Noctium.Verification.LedgerByteReadBounds

/-! Derive witness bounds from the indexed public Popeq group. Authentication
of the public groups and their correspondence with ledger bytes are external.
Compare decoded naturals before any field reduction. -/
namespace Noctium.Verification.LedgerReadTranscript

open NativeRelation Backend.LedgerReadOptimization

def atom (bytes : List UInt8) : Nat := Backend.Native.littleEndian (bytes.map UInt8.toNat)

def observed (groups : List (List Scalar)) (index : Nat) : Option (List Nat) :=
  groups[index]?.map (List.map Fin.val)

private def emit (w : Assignment) (row : Operand × List Operand) : List Scalar :=
  if row.1.read w = one then row.2.map (·.read w) else List.replicate row.2.length zero

private theorem group_at (p : Program) (w : Assignment) {index : Nat} {fields : List Operand}
    (atIndex : (impactRows p)[index]? = some (.immediate one, fields)) :
    observed (p.groups w) index = some (fields.map fun f => (f.read w).val) := by
  have same : p.groups w = (impactRows p).map (emit w) := by
    unfold Program.groups impactRows
    rw [List.map_filterMap]
    congr 1
    funext i
    cases i <;> rfl
  rw [same, observed, List.getElem?_map, atIndex]
  simp [emit, Operand.read, Function.comp_def]

/-- The authenticated group is specified independently of a candidate witness. -/
def UIntRead (groups : List (List Scalar)) (index : Nat) (bytes : List UInt8) : Prop :=
  bytes.length = 16 ∧ observed groups index = some [12, 1, 16, atom bytes]

theorem uint_equivalent (op : Operation) (hash : Hash) (streams : InputStreams)
    (w : Assignment) (groups : List (List Scalar)) (returns : List Scalar)
    (bytes : List UInt8) (ledger : UIntRead groups op.popeqGroup bytes) :
    ∃ original candidate,
      NativeRelationJson.decode op.strict = .ok original ∧
      NativeRelationJson.decode op.optimized = .ok candidate ∧
      (Satisfies hash candidate streams w groups returns ↔
       Satisfies hash original streams w groups returns) := by
  obtain ⟨original, candidate, before, after, strict, optimized, short, full, located⟩ :=
    op.exactRemoval
  refine ⟨original, candidate, strict, optimized, ?_⟩
  have same : original.groups w = candidate.groups w := by
    simp [full, Program.groups, short, List.filterMap_append]
  by_cases attached : original.groups w = groups
  · have readback := group_at original w located
    rw [attached, ledger.2] at readback
    have value : (w op.proofInput).val = atom bytes := by
      have last := congrArg (fun xs : List Nat => xs[3]?) (Option.some.inj readback)
      exact Option.some.inj last.symm
    have bound : UInt128ReadBound.BoundRead w op.proofInput := ⟨bytes, ledger.1, value⟩
    rw [full]
    exact UInt128ReadBound.equivalent_with_returns hash candidate streams w groups returns
      op.proofInput before after short bound
  · exact ⟨fun sat => False.elim (attached (same.trans sat.groups)),
      fun sat => False.elim (attached sat.groups)⟩

private def header (c : Backend.LedgerReadBound.RecordCertificate) : List Nat :=
  ([12, c.fieldWidths.length] ++ c.fieldWidths).map fun n => (scalar n).val

/-- Byte chunks follow the ledger's recorded order. Their widths and the
entire group must match, including the field count and field widths. -/
def RecordRead (groups : List (List Scalar)) (c : Backend.LedgerReadBound.RecordCertificate)
    (bytes : List (List UInt8)) : Prop :=
  c.chunks.map Prod.snd = bytes.map (fun bs => 8 * bs.length) ∧
    observed groups c.popeqGroup = some (header c ++ bytes.map atom)

private theorem all_bounds (w : Assignment) (chunks : List (String × Nat))
    (bytes : List (List UInt8))
    (widths : chunks.map Prod.snd = bytes.map (fun bs => 8 * bs.length))
    (values : chunks.map (fun c => (w c.1).val) = bytes.map atom) :
    ∀ c ∈ chunks, LedgerByteReadBounds.BoundChunk w c := by
  induction chunks generalizing bytes with
  | nil => simp
  | cons c rest ih =>
    cases bytes with
    | nil => simp at widths
    | cons bs tail =>
      obtain ⟨hw, ws⟩ := List.cons.inj widths
      obtain ⟨hv, vs⟩ := List.cons.inj values
      intro chunk mem
      rcases List.mem_cons.mp mem with rfl | later
      · exact ⟨bs, hw.symm, hv⟩
      · exact ih tail ws vs chunk later

theorem record_equivalent (op : RecordOperation) (hash : Hash) (streams : InputStreams)
    (w : Assignment) (groups : List (List Scalar)) (returns : List Scalar)
    (bytes : List (List UInt8)) (ledger : RecordRead groups op.certificate bytes) :
    ∃ original candidate,
      NativeRelationJson.decodeScalarCall op.strict = .ok original ∧
      NativeRelationJson.decodeScalarCall op.optimized = .ok candidate ∧
      candidate.arguments = original.arguments ∧
      (Satisfies hash original.body streams w groups returns ↔
       Satisfies hash candidate.body streams w groups returns) := by
  obtain ⟨original, candidate, strict, optimized, removed, located⟩ := op.exactRemoval
  refine ⟨original, candidate, strict, optimized, by rw [removed]; rfl, ?_⟩
  have same : candidate.body.groups w = original.body.groups w := by
    rw [removed]
    change (original.body.instructions.filter (retainRecordInstruction op.certificate.chunks)).filterMap
      _ = _
    rw [List.filterMap_filter, Program.groups]
    congr 1
    funext i
    cases i <;> simp [retainRecordInstruction]
  by_cases attached : original.body.groups w = groups
  · have readback := group_at original.body w located
    rw [attached, ledger.2] at readback
    have values : op.certificate.chunks.map (fun c => (w c.1).val) = bytes.map atom := by
      apply List.append_cancel_left (as := header op.certificate)
      simpa [recordPopeq, header, Operand.read, Function.comp_def] using
        (Option.some.inj readback).symm
    have bounds := all_bounds w _ bytes ledger.1 values
    rw [removed]
    exact LedgerByteReadBounds.equivalent original.body hash streams w groups returns _ bounds
  · exact ⟨fun sat => False.elim (attached sat.groups),
      fun sat => False.elim (attached (same.symm.trans sat.groups))⟩

end Noctium.Verification.LedgerReadTranscript
