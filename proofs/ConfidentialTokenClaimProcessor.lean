import proofs.ConfidentialTokenMintProcessorSound

/-! Replay the scalar claimMint caller from its native ZKIR bytes. The host
pins the file and supplies one qualified transient hash observation. This
processor checks the exact preimage at the hash row and uses the resulting
digest when replaying the subsequent Impact rows. -/

namespace OpenZeppelinPort.ConfidentialTokenClaimProcessor

open Noctium Noctium.Verification NativeRelation
open ConfidentialTokenMintRelation (Row)
open ConfidentialTokenMintProcessorScalar ConfidentialTokenMintProcessorRun
open ConfidentialTokenMintProcessorSound

def hashInputs : List Operand :=
  [.reference "%input_opening", .reference "%input_recipient_byte_31",
   .reference "%v119", .reference "%input_value"]

def hashRow : Instruction := .hash hashInputs "%v120"

def initial (publicTape privateTape activeTape : List Scalar) : ScalarState :=
  ⟨fun _ => none, publicTape, privateTape, activeTape, [], []⟩

/-- The ordinary scalar runner rejects hashes. Splitting at the checked
instruction therefore permits precisely one transient hash. -/
def replay (zkir : ArtifactBytes.Bytes) (publicTape privateTape activeTape preimage : List Scalar)
    (digest : Scalar) : Option ScalarState := do
  let p ← ((ArtifactBytes.parse zkir).bind NativeRelationJson.decode).toOption
  if p.outputArity = 0 ∧ p.communicationsCommitment = Bool.true ∧
      p.instructions.length = 208 ∧ p.instructions[198]? = some hashRow ∧
      p.instructions[207]? = some (.output []) then
    let before ← runRows (initial publicTape privateTape activeTape)
      ((p.instructions.take 198).map Row.scalar)
    if readMany before hashInputs = some preimage then
      let written ← put before "%v120" digest
      let after ← runRows written ((p.instructions.drop 199).map Row.scalar)
      finish after
    else none
  else none

variable {zkir : ArtifactBytes.Bytes} {publicTape privateTape activeTape preimage : List Scalar}
  {digest : Scalar} {final : ScalarState}

private structure Trace (p : Program) (before written : ScalarState)
    (publicTape privateTape activeTape preimage : List Scalar) (digest : Scalar)
    (final : ScalarState) : Prop where
  length : p.instructions.length = 208
  hashAt : p.instructions[198]? = some hashRow
  first : runRows (initial publicTape privateTape activeTape)
    ((p.instructions.take 198).map Row.scalar) = some before
  inputs : readMany before hashInputs = some preimage
  stored : put before "%v120" digest = some written
  last : runRows written ((p.instructions.drop 199).map Row.scalar) = some final
  consumed : final.publicTape = [] ∧ final.privateTape = [] ∧ final.activeTape = []

private theorem replay_trace
    (accepted : replay zkir publicTape privateTape activeTape preimage digest = some final) :
    ∃ p before written, (ArtifactBytes.parse zkir).bind NativeRelationJson.decode = .ok p ∧
      Trace p before written publicTape privateTape activeTape preimage digest final := by
  unfold replay at accepted
  obtain ⟨p, decoded, rest⟩ := Option.bind_eq_some_iff.mp accepted
  split at rest
  · rename_i layout
    obtain ⟨before, first, rest⟩ := Option.bind_eq_some_iff.mp rest
    split at rest
    · rename_i inputs
      obtain ⟨written, stored, rest⟩ := Option.bind_eq_some_iff.mp rest
      obtain ⟨after, last, done⟩ := Option.bind_eq_some_iff.mp rest
      obtain ⟨rfl, consumed⟩ := finish_exact_tapes done
      refine ⟨p, before, written, ?_, layout.2.2.1, layout.2.2.2.1, first, inputs,
        stored, last, consumed⟩
      cases h : (ArtifactBytes.parse zkir).bind NativeRelationJson.decode <;>
        simp [h, Except.toOption] at decoded
      rw [decoded]
    · contradiction
  · contradiction

/-- No host hash assumption is needed for conservation of the consumed
tapes or for binding the supplied hash pair to final, allocated wires. -/
theorem replay_bound
    (accepted : replay zkir publicTape privateTape activeTape preimage digest = some final) :
    (∃ p, (ArtifactBytes.parse zkir).bind NativeRelationJson.decode = .ok p ∧
      p.instructions.length = 208 ∧ p.instructions[198]? = some hashRow) ∧
    final.publicTape = [] ∧ final.privateTape = [] ∧ final.activeTape = [] ∧
    hashInputs.map (·.read (assignment final)) = preimage ∧
    final.memory "%v120" = some digest := by
  obtain ⟨p, _, _, decoded, trace⟩ := replay_trace accepted
  obtain ⟨pub, priv, active⟩ := trace.consumed
  have later := runRows_extends trace.last
  exact ⟨⟨p, decoded, trace.length, trace.hashAt⟩, pub, priv, active,
    readMany_stable (scalar_extends_trans (put_extends trace.stored) later) trace.inputs,
    later _ _ (put_preserves_existing trace.stored).2.1⟩

private theorem segment (ctx : EvalContext) (hash : Hash)
    {rows : List Instruction} {s middle : ScalarState}
    (ran : runRows s (rows.map Row.scalar) = some middle)
    (later : ScalarExtends middle final) :
    (∀ instruction ∈ rows, instruction.Holds hash (assignment final)) ∧
    s.publicTape = (rows.map Row.scalar).flatMap (rowPublic (assignment final)) ++
      middle.publicTape ∧
    s.privateTape = (rows.map Row.scalar).flatMap (rowPrivate (assignment final)) ++
      middle.privateTape ∧
    middle.groups = s.groups ++ (rows.map Row.scalar).flatMap (rowGroups (assignment final)) ∧
    s.activeTape = (rows.map Row.scalar).flatMap (rowActive (assignment final)) ++
      middle.activeTape ∧
    middle.skips = s.skips ++ (rows.map Row.scalar).flatMap (rowSkips (assignment final)) := by
  induction rows generalizing s with
  | nil =>
    simp [runRows] at ran
    subst middle
    simp
  | cons i rest ih =>
    obtain ⟨next, head, tail⟩ := Option.bind_eq_some_iff.mp ran
    have extended := scalar_extends_trans (runRows_extends tail) later
    obtain ⟨pub, priv, active, groups, skips⟩ := scalar_step_observes head extended
    obtain ⟨holds, pubRest, privRest, groupsRest, activeRest, skipsRest⟩ := ih tail
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro j hMem
      rcases List.mem_cons.mp hMem with rfl | other
      · exact scalar_step_holds_after ctx hash head extended
      · exact holds _ other
    · rw [pub, pubRest]
      simp [List.append_assoc]
    · rw [priv, privRest]
      simp [List.append_assoc]
    · rw [groupsRest, groups]
      simp [List.append_assoc]
    · rw [active, activeRest]
      simp [List.append_assoc]
    · rw [skipsRest, skips]
      simp [List.append_assoc]

private theorem native_observations (p : Program) (w : Assignment) :
    p.inputValues .public w = (p.instructions.map Row.scalar).flatMap (rowPublic w) ∧
    p.inputValues .private w = (p.instructions.map Row.scalar).flatMap (rowPrivate w) ∧
    p.groups w = (p.instructions.map Row.scalar).flatMap (rowGroups w) ∧
    p.skips w = (p.instructions.map Row.scalar).flatMap (rowSkips w) := by
  unfold Program.inputValues Program.groups Program.skips
  rw [impactRows_eq, skipRows_eq]
  induction p.instructions with
  | nil => exact ⟨rfl, rfl, rfl, rfl⟩
  | cons i rest ih =>
    obtain ⟨pub, priv, groups, skips⟩ := ih
    cases i <;> simp only [List.map_cons, List.flatMap_cons, List.filterMap_cons,
      rowPublic, rowPrivate, ConfidentialTokenMintNativeMeaning.impactFields,
      ConfidentialTokenMintNativeMeaning.impactSkip, pub, priv, groups, skips]
    case input visibility name => cases visibility <;> exact ⟨rfl, rfl, trivial, trivial⟩
    all_goals exact ⟨rfl, rfl, trivial, trivial⟩

/-- With the single qualified hash observation, every scalar constraint,
both ordered input tapes and all public groups agree with the independently
decoded native relation. No satisfying assignment is a premise. -/
theorem replay_satisfies_and_schedule (ctx : EvalContext) (hash : Hash)
    (observed : hash preimage = digest)
    (accepted : replay zkir publicTape privateTape activeTape preimage digest = some final) :
    ∃ p, (ArtifactBytes.parse zkir).bind NativeRelationJson.decode = .ok p ∧
      CircuitSatisfies hash p ⟨publicTape, privateTape⟩ (assignment final) final.groups ∧
      activeTape = (p.instructions.map Row.scalar).flatMap (rowActive (assignment final)) ∧
      p.skips (assignment final) = final.skips := by
  obtain ⟨p, before, written, decoded, trace⟩ := replay_trace accepted
  have bound : 198 < p.instructions.length := by rw [trace.length]; decide
  have atIndex : p.instructions[198] = hashRow := by
    simpa [List.getElem?_eq_getElem bound] using trace.hashAt
  have splitRows : p.instructions =
      p.instructions.take 198 ++ hashRow :: p.instructions.drop 199 := by
    rw [← atIndex, ← List.drop_eq_getElem_cons bound, List.take_append_drop]
  have later := runRows_extends trace.last
  have beforeLater := scalar_extends_trans (put_extends trace.stored) later
  have hashHolds : hashRow.Holds hash (assignment final) := by
    change assignment final "%v120" = hash (hashInputs.map (·.read (assignment final)))
    rw [readMany_stable beforeLater trace.inputs, observed]
    exact assigned_stable later (put_preserves_existing trace.stored).2.1
  obtain ⟨first, pub, priv, groups, active, skips⟩ := segment ctx hash trace.first beforeLater
  obtain ⟨last, pubRest, privRest, groupsRest, activeRest, skipsRest⟩ :=
    segment ctx hash trace.last (scalar_extends_refl _)
  obtain ⟨pubMid, privMid, activeMid, groupsMid, skipsMid⟩ := put_observes trace.stored
  obtain ⟨pubDone, privDone, activeDone⟩ := trace.consumed
  obtain ⟨pubEq, privEq, groupsEq, skipsEq⟩ := native_observations p (assignment final)
  refine ⟨p, decoded, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro i hMem
    rw [splitRows, List.mem_append, List.mem_cons] at hMem
    rcases hMem with prior | rfl | after
    · exact first _ prior
    · exact hashHolds
    · exact last _ after
  · rw [pubEq, splitRows]
    rw [pubMid, pubRest, pubDone] at pub
    simpa [initial, hashRow, rowPublic] using pub.symm
  · rw [privEq, splitRows]
    rw [privMid, privRest, privDone] at priv
    simpa [initial, hashRow, rowPrivate] using priv.symm
  · rw [groupsEq, splitRows]
    rw [← groupsMid, groups] at groupsRest
    simpa [initial, hashRow, rowGroups, ConfidentialTokenMintNativeMeaning.impactFields]
      using groupsRest.symm
  · rw [splitRows]
    rw [activeMid, activeRest, activeDone] at active
    simpa [initial, hashRow, rowActive] using active
  · rw [skipsEq, splitRows]
    rw [← skipsMid, skips] at skipsRest
    simpa [initial, hashRow, rowSkips] using skipsRest.symm

theorem replay_satisfies (ctx : EvalContext) (hash : Hash)
    (observed : hash preimage = digest)
    (accepted : replay zkir publicTape privateTape activeTape preimage digest = some final) :
    ∃ p, (ArtifactBytes.parse zkir).bind NativeRelationJson.decode = .ok p ∧
      CircuitSatisfies hash p ⟨publicTape, privateTape⟩ (assignment final) final.groups := by
  obtain ⟨p, decoded, sat, _, _⟩ := replay_satisfies_and_schedule ctx hash observed accepted
  exact ⟨p, decoded, sat⟩

end OpenZeppelinPort.ConfidentialTokenClaimProcessor
