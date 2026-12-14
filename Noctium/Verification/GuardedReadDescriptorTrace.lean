import Noctium.Verification.GenericStateCheckedReadTrace
import Noctium.Verification.GenericStateGuardTape

namespace Noctium.Verification.GuardedReadDescriptorTrace

open Backend
open GenericStateCheckedReadTrace

private theorem bind_ok {α β : Type} {first : Except ε α}
    {next : α → Except ε β} {result : β} :
    (first >>= next) = .ok result ↔
      ∃ value, first = .ok value ∧ next value = .ok result := by
  cases first <;> simp [Bind.bind, Except.bind]

private theorem selected_guard_mem (guards : List (Option (Expr .bool)))
    (index : Nat) (condition : Expr .bool)
    (selected : guards[index]?.getD none = some condition) :
    some condition ∈ guards := by
  cases found : guards[index]? with
  | none => simp [found] at selected
  | some guard =>
    have same : guard = some condition := by simpa [found] using selected
    exact same ▸ List.mem_of_getElem? found

/-- Every supported source effect preserves the current read tape as a prefix.
The suffix may contain an absence witness as well as scalar read descriptors. -/
theorem appendEffectWithActivity_guarded_reads_append
    (state : List StateDecl) (effect : Effect) (guard : Option (Expr .bool))
    (scope : GuardedScalarReadEffect guard effect) (before after : Impact.Plan)
    (noPagedMapWrite : MapWriteTargetDisjoint before.pagedBindings effect)
    (accepted : Impact.appendEffectWithActivity state effect guard before = .ok after) :
    ∃ added, after.reads = before.reads ++ added ∧
      ∀ read ∈ added, read.components = [] ∧ read.guard = guard := by
  cases scope with
  | unguarded sourceScope =>
    obtain ⟨raw, appended, _, sameReads⟩ :=
      GuardedEffectPrefix.appendEffectWithActivity_none_result
        state effect before after accepted
    cases sourceScope with
    | readCell name destination ty =>
      simp only [Impact.appendEffect, bind_ok] at appended
      obtain ⟨_, _, _, _, resultAccepted⟩ := appended
      simp only [Pure.pure, Except.pure] at resultAccepted
      have stateEq := Except.ok.inj resultAccepted
      let read := raw.reads[before.reads.length]?.getD {name := destination, ty}
      have readsShape : raw.reads = before.reads ++ [read] := by
        simp [read, stateEq.symm]
      have componentsEmpty : read.components = [] := by simp [read, stateEq.symm]
      exact ⟨[read], sameReads.trans readsShape, by
        intro item member
        have itemEq := List.mem_singleton.mp member
        subst item
        exact ⟨componentsEmpty, by simp [read, stateEq.symm]⟩⟩
    | readMap name destination keyTy valueTy key =>
      have readsShape := GuardedEffectPrefix.appendEffect_readMap_read_suffix
        state name destination keyTy valueTy key before raw appended
      exact ⟨[{name := destination, ty := valueTy}], sameReads.trans readsShape, by
        intro item member
        have itemEq := List.mem_singleton.mp member
        subst item
        exact ⟨rfl, rfl⟩⟩
    | requireAbsent name keyTy key =>
      simp only [Impact.appendEffect, bind_ok] at appended
      obtain ⟨_, _, _, _, resultAccepted⟩ := appended
      simp only [Pure.pure, Except.pure] at resultAccepted
      have stateEq := Except.ok.inj resultAccepted
      let read := raw.reads[before.reads.length]?.getD
        {name := "_noctium_absence_" ++ toString before.reads.length, ty := .bool}
      have readsShape : raw.reads = before.reads ++ [read] := by
        simp [read, stateEq.symm]
      have componentsEmpty : read.components = [] := by simp [read, stateEq.symm]
      exact ⟨[read], sameReads.trans readsShape, by
        intro item member
        have itemEq := List.mem_singleton.mp member
        subst item
        exact ⟨componentsEmpty, by simp [read, stateEq.symm]⟩⟩
    | require condition =>
      simp only [Impact.appendEffect] at appended
      have resultEq := Except.ok.inj appended
      have readsSame : raw.reads = before.reads := by
        rw [← resultEq]
      exact ⟨[], by
        calc
          after.reads = raw.reads := sameReads
          _ = before.reads := readsSame
          _ = before.reads ++ [] := by simp, by
        intro read member
        simp at member⟩
    | writeCell name ty value =>
      simp only [Impact.appendEffect, bind_ok] at appended
      obtain ⟨_, _, _, _, resultAccepted⟩ := appended
      simp only [Pure.pure, Except.pure] at resultAccepted
      have readsSame : raw.reads = before.reads := by
        rw [← Except.ok.inj resultAccepted]
      exact ⟨[], by
        calc
          after.reads = raw.reads := sameReads
          _ = before.reads := readsSame
          _ = before.reads ++ [] := by simp, by
        intro read member
        simp at member⟩
    | writeMap name keyTy valueTy key value =>
      have noPagedBinding : before.pagedBindings.find?
          (fun binding => binding.pages == name) = none := by
        simpa [GuardedEffectPrefix.ReadTraceNoPagedMapWrite] using noPagedMapWrite
      have readsSame := GuardedEffectPrefix.appendEffectWithActivity_unguarded_writeMap_no_reads
        state name keyTy valueTy key value before after noPagedBinding accepted
      exact ⟨[], by
        simpa using readsSame, by
        intro read member
        simp at member⟩
  | readCell condition name destination ty =>
    obtain ⟨_, _, read, _, _, readGuard, readsShape, _, _⟩ :=
      GuardedEffectPrefix.appendEffectWithActivity_readCell_provenance
        state name destination ty condition before after accepted
    obtain ⟨componentRead, componentReadsShape, componentsEmpty⟩ :=
      GuardedEffectPrefix.appendEffectWithActivity_readCell_components_empty
        state name destination ty condition before after accepted
    have suffixEq := List.append_cancel_left (readsShape.symm.trans componentReadsShape)
    have readEq : read = componentRead := by
      exact (List.cons.inj suffixEq).1
    exact ⟨[read], readsShape, by
      intro item member
      have itemEq := List.mem_singleton.mp member
      subst item
      exact ⟨readEq ▸ componentsEmpty, readGuard⟩⟩
  | readMap condition name destination keyTy valueTy key =>
    have readsShape := GuardedEffectPrefix.appendEffectWithActivity_readMap_read_suffix
      state name destination keyTy valueTy key condition before after accepted
    exact ⟨[{name := destination, ty := valueTy, guard := some condition}], readsShape, by
      intro item member
      have itemEq := List.mem_singleton.mp member
      subst item
      exact ⟨rfl, rfl⟩⟩
  | writeCell condition name ty value =>
    have readsSame := GuardedEffectPrefix.appendEffectWithActivity_guarded_writeCell_no_reads
      state name ty value condition before after accepted
    exact ⟨[], by
      calc
        after.reads = before.reads := readsSame
        _ = before.reads ++ [] := by simp, by
      intro read member
      simp at member⟩
  | writeMap condition name keyTy valueTy key value =>
    have noPagedBinding : before.pagedBindings.find?
        (fun binding => binding.pages == name) = none := by
      simpa [GuardedEffectPrefix.ReadTraceNoPagedMapWrite] using noPagedMapWrite
    have readsSame := GuardedEffectPrefix.appendEffectWithActivity_guarded_writeMap_no_reads
      state name keyTy valueTy key value condition before after noPagedBinding accepted
    exact ⟨[], by
      calc
        after.reads = before.reads := readsSame
        _ = before.reads ++ [] := by simp, by
      intro read member
      simp at member⟩
  | require condition required =>
    have readsSame := GuardedEffectPrefix.appendEffectWithActivity_guarded_require_no_reads
      state condition required before after accepted
    exact ⟨[], by
      calc
        after.reads = before.reads := readsSame
        _ = before.reads ++ [] := by simp, by
      intro read member
      simp at member⟩

private theorem guardedTrace_reads_append
    (state : List StateDecl) (guards : List (Option (Expr .bool)))
    (items : List (Effect × Nat)) (initial result : Impact.Plan) (offsets : List Nat)
    (scope : GuardedScalarReadEffects guards items)
    (noPagedMapWrites : MapWriteItemsDisjoint initial.pagedBindings items)
    (trace : Impact.GuardedEffectTrace state guards items initial result offsets) :
    ∃ added, result.reads = initial.reads ++ added ∧
      ∀ read ∈ added, read.components = [] ∧
        ∀ condition, read.guard = some condition → some condition ∈ guards := by
  induction trace with
  | nil => exact ⟨[], by simp⟩
  | @cons item rest before next result offsets step tail ih =>
    have headScope : GuardedScalarReadEffect
        (guards[item.2]?.getD none) item.1 := by
      apply scope
      simp
    have tailScope : GuardedScalarReadEffects guards rest := by
      intro later member
      apply scope later
      simp [member]
    have noPagedStep : MapWriteTargetDisjoint before.pagedBindings item.1 := by
      apply noPagedMapWrites item.1
      simp
    have middleBindings := GuardedEffectPrefix.appendEffectWithActivity_pagedBindings
      state item.1 (guards[item.2]?.getD none) before next
      (guardedScalarReadEffect_prefixScope headScope)
      (by simpa [GuardedEffectPrefix.ReadTraceNoPagedMapWrite,
        MapWriteTargetDisjoint] using noPagedStep) step
    have tailNoPaged : MapWriteItemsDisjoint next.pagedBindings rest := by
      intro effect member
      change MapWriteTargetDisjoint next.pagedBindings effect
      rw [middleBindings]
      apply noPagedMapWrites effect
      simp [member]
    obtain ⟨added, headReads, headComponents⟩ := appendEffectWithActivity_guarded_reads_append
      state item.1 (guards[item.2]?.getD none) headScope before next noPagedStep step
    obtain ⟨later, tailReads, tailComponents⟩ := ih tailScope tailNoPaged
    refine ⟨added ++ later, ?_⟩
    constructor
    · rw [tailReads, headReads]
      simp [List.append_assoc]
    · intro read member
      rcases List.mem_append.mp member with head | tail
      · rcases headComponents read head with ⟨components, guardShape⟩
        refine ⟨components, ?_⟩
        intro condition readGuard
        have selected : guards[item.2]?.getD none = some condition :=
          guardShape.symm.trans readGuard
        exact selected_guard_mem guards item.2 condition selected
      · exact tailComponents read tail

private theorem guardedTrace_read_descriptor
    (state : List StateDecl) (guards : List (Option (Expr .bool)))
    (items : List (Effect × Nat)) (initial result : Impact.Plan) (offsets : List Nat)
    (scope : GuardedScalarReadEffects guards items)
    (noPagedMapWrites : MapWriteItemsDisjoint initial.pagedBindings items)
    (trace : Impact.GuardedEffectTrace state guards items initial result offsets)
    (target : Effect × Nat) (condition : Expr .bool)
    (descriptor : Impact.Read → Prop) (member : target ∈ items)
    (sourceGuard : guards[target.2]?.getD none = some condition)
    (selected : ∀ before next,
      Impact.appendEffectWithActivity state target.1 (some condition) before = .ok next →
      ∃ read : Impact.Read, next.reads = before.reads ++ [read] ∧ descriptor read) :
    ∃ (beforeTarget suffix : List Impact.Read) (read : Impact.Read),
      result.reads = initial.reads ++ beforeTarget ++ [read] ++ suffix ∧
      descriptor read := by
  induction trace with
  | nil => simp at member
  | @cons item rest before next result offsets step tail ih =>
    have headScope : GuardedScalarReadEffect
        (guards[item.2]?.getD none) item.1 := by
      apply scope
      simp
    have tailScope : GuardedScalarReadEffects guards rest := by
      intro laterItem member
      apply scope laterItem
      simp [member]
    have noPagedStep : MapWriteTargetDisjoint before.pagedBindings item.1 := by
      apply noPagedMapWrites item.1
      simp
    have middleBindings := GuardedEffectPrefix.appendEffectWithActivity_pagedBindings
      state item.1 (guards[item.2]?.getD none) before next
      (guardedScalarReadEffect_prefixScope headScope)
      (by simpa [GuardedEffectPrefix.ReadTraceNoPagedMapWrite,
        MapWriteTargetDisjoint] using noPagedStep) step
    have tailNoPaged : MapWriteItemsDisjoint next.pagedBindings rest := by
      intro effect laterMember
      change MapWriteTargetDisjoint next.pagedBindings effect
      rw [middleBindings]
      apply noPagedMapWrites effect
      simp [laterMember]
    rcases List.mem_cons.mp member with head | later
    · cases head
      have headStep : Impact.appendEffectWithActivity state target.1
          (some condition) before = .ok next := by
        simpa [sourceGuard] using step
      obtain ⟨read, headReads, readSelected⟩ := selected before next headStep
      obtain ⟨afterTarget, tailReads, _⟩ := guardedTrace_reads_append
        state guards rest next result offsets tailScope tailNoPaged tail
      refine ⟨[], afterTarget, read, ?_, readSelected⟩
      rw [tailReads, headReads]
      simp [List.append_assoc]
    · obtain ⟨beforeTarget, suffix, read, readsShape, readSelected⟩ :=
        ih tailScope tailNoPaged later
      obtain ⟨added, headReads, _⟩ := appendEffectWithActivity_guarded_reads_append
        state item.1 (guards[item.2]?.getD none) headScope before next noPagedStep step
      refine ⟨added ++ beforeTarget, suffix, read, ?_, readSelected⟩
      rw [readsShape, headReads]
      simp [List.append_assoc]

private theorem descriptor_mem_after_public_prefix
    {initial result : Impact.Plan} {beforeTarget suffix : List Impact.Read}
    {read : Impact.Read}
    (readsShape : result.reads = initial.reads ++ beforeTarget ++ [read] ++ suffix) :
    read ∈ result.reads.drop initial.reads.length := by
  rw [readsShape]
  simp

private theorem entry_noPagedMapWriteItems (entry : Entrypoint)
    (inputPlan : Impact.Plan)
    (prefixAccepted : Impact.publicInputPlan entry.circuit.inputs
      {pagedBindings := entry.pagedBindings} = .ok inputPlan)
    (noPagedMapWrites : ∀ inputPlan,
      Impact.publicInputPlan entry.circuit.inputs
        {pagedBindings := entry.pagedBindings} = .ok inputPlan →
      MapWriteTargetsDisjoint inputPlan.pagedBindings entry.effects) :
    MapWriteItemsDisjoint inputPlan.pagedBindings entry.effects.zipIdx := by
  change MapWriteTargetsDisjoint inputPlan.pagedBindings
    ((entry.effects.zipIdx).map Prod.fst)
  have zippedEffects : (entry.effects.zipIdx).map Prod.fst = entry.effects := by
    induction entry.effects with
    | nil => rfl
    | cons effect rest ih => simp
  rw [zippedEffects]
  exact noPagedMapWrites inputPlan prefixAccepted

private theorem lower_post_public_read_facts
    (state : List StateDecl) (ep : Entrypoint) (plan : Impact.Plan)
    (lowered : Impact.lower state ep = .ok plan)
    (scope : GuardedScalarReadEffects ep.effectGuards ep.effects.zipIdx)
    (noPagedMapWrites : ∀ inputPlan,
      Impact.publicInputPlan ep.circuit.inputs
        {pagedBindings := ep.pagedBindings} = .ok inputPlan →
      MapWriteTargetsDisjoint inputPlan.pagedBindings ep.effects) :
    ∀ readSpec ∈ plan.reads.drop (Impact.publicInputReadCount ep.circuit.inputs),
      readSpec.components = [] ∧
        ∀ guard, readSpec.guard = some guard → some guard ∈ ep.effectGuards := by
  obtain ⟨_, inputPlan, _, prefixAccepted, trace⟩ :=
    GenericStateAdmissionPrefix.lower_guarded_effect_trace state ep plan lowered
  have noPagedIndexed := entry_noPagedMapWriteItems ep inputPlan prefixAccepted noPagedMapWrites
  obtain ⟨added, readsShape, readFacts⟩ :=
    guardedTrace_reads_append state ep.effectGuards ep.effects.zipIdx inputPlan plan _
      scope noPagedIndexed trace
  have inputCount := GenericStateAdmissionPrefix.publicInputPlan_readCount_from
    ep.circuit.inputs {pagedBindings := ep.pagedBindings} inputPlan rfl prefixAccepted
  have postReads :
      plan.reads.drop (Impact.publicInputReadCount ep.circuit.inputs) = added := by
    rw [readsShape, ← inputCount]
    simp
  intro readSpec member
  rw [postReads] at member
  exact readFacts readSpec member

/-- Every descriptor emitted by the accepted scoped effect trace after the
public-input prefix has an empty component list. This includes generated
absence witnesses from unguarded requireAbsent effects. -/
theorem lower_post_public_read_components
    (state : List StateDecl) (ep : Entrypoint) (plan : Impact.Plan)
    (lowered : Impact.lower state ep = .ok plan)
    (scope : GuardedScalarReadEffects ep.effectGuards ep.effects.zipIdx)
    (noPagedMapWrites : ∀ inputPlan,
      Impact.publicInputPlan ep.circuit.inputs
        {pagedBindings := ep.pagedBindings} = .ok inputPlan →
      MapWriteTargetsDisjoint inputPlan.pagedBindings ep.effects) :
    ∀ readSpec ∈ plan.reads.drop
      (Impact.publicInputReadCount ep.circuit.inputs), readSpec.components = [] := by
  intro readSpec member
  exact (lower_post_public_read_facts state ep plan lowered scope noPagedMapWrites
    readSpec member).1

private theorem appendEffectWithActivity_guarded_read_components_with_paged_markers
    (state : List StateDecl) (effect : Effect) (guard : Option (Expr .bool))
    (scope : GuardedScalarReadEffect guard effect) (before after : Impact.Plan)
    (accepted : Impact.appendEffectWithActivity state effect guard before = .ok after) :
    ∃ added, after.reads = before.reads ++ added ∧
      ∀ read ∈ added, read.components = [] := by
  cases scope with
  | unguarded sourceScope =>
    obtain ⟨raw, appended, _, sameReads⟩ :=
      GuardedEffectPrefix.appendEffectWithActivity_none_result
        state effect before after accepted
    cases sourceScope with
    | readCell name destination ty =>
      simp only [Impact.appendEffect, bind_ok] at appended
      obtain ⟨_, _, _, _, resultAccepted⟩ := appended
      simp only [Pure.pure, Except.pure] at resultAccepted
      have stateEq := Except.ok.inj resultAccepted
      let read := raw.reads[before.reads.length]?.getD {name := destination, ty}
      have readsShape : raw.reads = before.reads ++ [read] := by
        simp [read, stateEq.symm]
      have componentsEmpty : read.components = [] := by simp [read, stateEq.symm]
      exact ⟨[read], sameReads.trans readsShape, by
        intro item member
        have itemEq := List.mem_singleton.mp member
        subst item
        exact componentsEmpty⟩
    | readMap name destination keyTy valueTy key =>
      have readsShape := GuardedEffectPrefix.appendEffect_readMap_read_suffix
        state name destination keyTy valueTy key before raw appended
      exact ⟨[{name := destination, ty := valueTy}], sameReads.trans readsShape, by
        intro item member
        have itemEq := List.mem_singleton.mp member
        subst item
        rfl⟩
    | requireAbsent name keyTy key =>
      simp only [Impact.appendEffect, bind_ok] at appended
      obtain ⟨_, _, _, _, resultAccepted⟩ := appended
      simp only [Pure.pure, Except.pure] at resultAccepted
      have stateEq := Except.ok.inj resultAccepted
      let read := raw.reads[before.reads.length]?.getD
        {name := "_noctium_absence_" ++ toString before.reads.length, ty := .bool}
      have readsShape : raw.reads = before.reads ++ [read] := by
        simp [read, stateEq.symm]
      have componentsEmpty : read.components = [] := by simp [read, stateEq.symm]
      exact ⟨[read], sameReads.trans readsShape, by
        intro item member
        have itemEq := List.mem_singleton.mp member
        subst item
        exact componentsEmpty⟩
    | require condition =>
      simp only [Impact.appendEffect] at appended
      have resultEq := Except.ok.inj appended
      have readsSame : raw.reads = before.reads := by rw [← resultEq]
      exact ⟨[], by
        calc
          after.reads = raw.reads := sameReads
          _ = before.reads := readsSame
          _ = before.reads ++ [] := by simp, by
        intro read member
        simp at member⟩
    | writeCell name ty value =>
      simp only [Impact.appendEffect, bind_ok] at appended
      obtain ⟨_, _, _, _, resultAccepted⟩ := appended
      simp only [Pure.pure, Except.pure] at resultAccepted
      have readsSame : raw.reads = before.reads := by
        rw [← Except.ok.inj resultAccepted]
      exact ⟨[], by
        calc
          after.reads = raw.reads := sameReads
          _ = before.reads := readsSame
          _ = before.reads ++ [] := by simp, by
        intro read member
        simp at member⟩
    | writeMap name keyTy valueTy key value =>
      cases bound : before.pagedBindings.find?
          (fun binding => binding.pages == name) with
      | none =>
        have noPagedBinding : before.pagedBindings.find?
            (fun binding => binding.pages == name) = none := bound
        have readsSame := GuardedEffectPrefix.appendEffectWithActivity_unguarded_writeMap_no_reads
          state name keyTy valueTy key value before after noPagedBinding accepted
        exact ⟨[], by simpa using readsSame, by
          intro read member
          simp at member⟩
      | some binding =>
        have boundBinding : before.pagedBindings.find?
            (fun item => item.pages == name) ≠ none := by
          rw [bound]
          simp
        obtain ⟨_, _, _, _, _, _, _, rawReads, _, _, _⟩ :=
          Impact.appendEffect_pagedMapWrite_operation_shape state name keyTy valueTy
            key value before raw boundBinding appended
        let read : Impact.Read :=
          {name := GenericStateGuardTape.pagedMarkerName before.reads.length, ty := .bool}
        have rawReadsShape : raw.reads = before.reads ++ [read] := by
          simpa [read, GenericStateGuardTape.pagedMarkerName] using rawReads
        exact ⟨[read], sameReads.trans rawReadsShape, by
          intro item member
          have itemEq := List.mem_singleton.mp member
          subst item
          rfl⟩
  | readCell condition name destination ty =>
    obtain ⟨read, readsShape, componentsEmpty⟩ :=
      GuardedEffectPrefix.appendEffectWithActivity_readCell_components_empty
        state name destination ty condition before after accepted
    exact ⟨[read], readsShape, by
      intro item member
      have itemEq := List.mem_singleton.mp member
      subst item
      exact componentsEmpty⟩
  | readMap condition name destination keyTy valueTy key =>
    have readsShape := GuardedEffectPrefix.appendEffectWithActivity_readMap_read_suffix
      state name destination keyTy valueTy key condition before after accepted
    exact ⟨[{name := destination, ty := valueTy, guard := some condition}], readsShape, by
      intro item member
      have itemEq := List.mem_singleton.mp member
      subst item
      rfl⟩
  | writeCell condition name ty value =>
    have readsSame := GuardedEffectPrefix.appendEffectWithActivity_guarded_writeCell_no_reads
      state name ty value condition before after accepted
    exact ⟨[], by
      calc
        after.reads = before.reads := readsSame
        _ = before.reads ++ [] := by simp, by
      intro read member
      simp at member⟩
  | writeMap condition name keyTy valueTy key value =>
    cases bound : before.pagedBindings.find?
        (fun binding => binding.pages == name) with
    | none =>
      have noPagedBinding : before.pagedBindings.find?
          (fun binding => binding.pages == name) = none := bound
      have readsSame := GuardedEffectPrefix.appendEffectWithActivity_guarded_writeMap_no_reads
        state name keyTy valueTy key value condition before after noPagedBinding accepted
      exact ⟨[], by
        calc
          after.reads = before.reads := readsSame
          _ = before.reads ++ [] := by simp, by
        intro read member
        simp at member⟩
    | some binding =>
      unfold Impact.appendEffectWithActivity at accepted
      simp only [bind_ok] at accepted
      rcases accepted with ⟨lowered, loweredAccepted, raw, rawAccepted, wrapperAccepted⟩
      have effectShape : ∃ guardedKey : Expr keyTy, ∃ guardedValue : Expr valueTy,
          lowered = .writeMap name keyTy valueTy guardedKey guardedValue := by
        simp only [Pure.pure, Except.pure] at loweredAccepted
        cases loweredAccepted
        exact ⟨_, _, rfl⟩
      obtain ⟨guardedKey, guardedValue, rfl⟩ := effectShape
      have boundBinding : before.pagedBindings.find?
          (fun item => item.pages == name) ≠ none := by
        rw [bound]
        simp
      obtain ⟨_, _, _, _, _, _, _, rawReads, _, _, _⟩ :=
        Impact.appendEffect_pagedMapWrite_operation_shape state name keyTy valueTy
          guardedKey guardedValue before raw boundBinding rawAccepted
      have wrapperReads : after.reads = raw.reads := by
        have projected := congrArg (Except.map Impact.Plan.reads) wrapperAccepted
        cases activity : before.activityGuards <;>
          simp [activity, Pure.pure, Except.pure, Except.map] at projected
        all_goals exact projected.symm
      let read : Impact.Read :=
        {name := GenericStateGuardTape.pagedMarkerName before.reads.length, ty := .bool}
      have rawReadsShape : raw.reads = before.reads ++ [read] := by
        simpa [read, GenericStateGuardTape.pagedMarkerName] using rawReads
      exact ⟨[read], wrapperReads.trans rawReadsShape, by
        intro item member
        have itemEq := List.mem_singleton.mp member
        subst item
        rfl⟩
  | require condition required =>
    have readsSame := GuardedEffectPrefix.appendEffectWithActivity_guarded_require_no_reads
      state condition required before after accepted
    exact ⟨[], by
      calc
        after.reads = before.reads := readsSame
        _ = before.reads ++ [] := by simp, by
      intro read member
      simp at member⟩

private theorem guardedTrace_reads_components_with_paged_markers
    (state : List StateDecl) (guards : List (Option (Expr .bool)))
    (items : List (Effect × Nat)) (initial result : Impact.Plan) (offsets : List Nat)
    (scope : GuardedScalarReadEffects guards items)
    (trace : Impact.GuardedEffectTrace state guards items initial result offsets) :
    ∃ added, result.reads = initial.reads ++ added ∧
      ∀ read ∈ added, read.components = [] := by
  induction trace with
  | nil => exact ⟨[], by simp⟩
  | @cons item rest before next result offsets step tail ih =>
    have headScope : GuardedScalarReadEffect
        (guards[item.2]?.getD none) item.1 := by
      apply scope
      simp
    have tailScope : GuardedScalarReadEffects guards rest := by
      intro later member
      apply scope later
      simp [member]
    obtain ⟨added, headReads, headComponents⟩ :=
      appendEffectWithActivity_guarded_read_components_with_paged_markers
        state item.1 (guards[item.2]?.getD none) headScope before next step
    obtain ⟨later, tailReads, tailComponents⟩ := ih tailScope
    refine ⟨added ++ later, ?_, ?_⟩
    · rw [tailReads, headReads]
      simp [List.append_assoc]
    · intro read member
      rcases List.mem_append.mp member with head | tail
      · exact headComponents read head
      · exact tailComponents read tail

/-- Accepted lowering emits plain component-free descriptors for all source
reads and production-generated paged marker reads. The returned input plan is
the exact public-input plan used by lowering, and its marker-aware read chunks
match the lowered metadata suffix. No exclusion on paged Map writes is needed. -/
theorem lower_post_public_read_components_with_paged_markers
    (state : List StateDecl) (ep : Entrypoint) (plan : Impact.Plan)
    (lowered : Impact.lower state ep = .ok plan)
    (scope : GuardedScalarReadEffects ep.effectGuards ep.effects.zipIdx) :
    ∃ inputPlan,
      Impact.publicInputPlan ep.circuit.inputs
        {pagedBindings := ep.pagedBindings} = .ok inputPlan ∧
      GenericStateCheckedReadTrace.planReadMetadata plan =
        GenericStateCheckedReadTrace.planReadMetadata inputPlan ++
          (GenericStateGuardTape.readChunksWithPagedMarkers inputPlan.pagedBindings
            ep.effects inputPlan.reads.length).flatten ∧
      ∀ read ∈ plan.reads.drop inputPlan.reads.length, read.components = [] := by
  obtain ⟨_, inputPlan, _, prefixAccepted, trace⟩ :=
    GenericStateAdmissionPrefix.lower_guarded_effect_trace state ep plan lowered
  obtain ⟨metadataInputPlan, metadataPrefix, metadataShape⟩ :=
    GenericStateGuardTape.lower_read_metadata_with_paged_markers
      state ep plan lowered scope
  have sameInputPlan : metadataInputPlan = inputPlan :=
    Except.ok.inj (metadataPrefix.symm.trans prefixAccepted)
  subst metadataInputPlan
  obtain ⟨added, readsShape, componentsEmpty⟩ :=
    guardedTrace_reads_components_with_paged_markers state ep.effectGuards
      ep.effects.zipIdx inputPlan plan _ scope trace
  have postReads : plan.reads.drop inputPlan.reads.length = added := by
    rw [readsShape]
    simp
  exact ⟨inputPlan, prefixAccepted, metadataShape, by
    intro read member
    rw [postReads] at member
    exact componentsEmpty read member⟩

/-- Every guarded descriptor after the public-input prefix carries a guard
from the source entrypoint's effect guards. Unguarded generated absence
witnesses retain `none` through the same accepted read trace. -/
theorem lower_post_public_read_guard_mem
    (state : List StateDecl) (ep : Entrypoint) (plan : Impact.Plan)
    (lowered : Impact.lower state ep = .ok plan)
    (scope : GuardedScalarReadEffects ep.effectGuards ep.effects.zipIdx)
    (noPagedMapWrites : ∀ inputPlan,
      Impact.publicInputPlan ep.circuit.inputs
        {pagedBindings := ep.pagedBindings} = .ok inputPlan →
      MapWriteTargetsDisjoint inputPlan.pagedBindings ep.effects) :
    ∀ readSpec ∈ plan.reads.drop
      (Impact.publicInputReadCount ep.circuit.inputs),
        ∀ guard, readSpec.guard = some guard → some guard ∈ ep.effectGuards := by
  intro readSpec member guard guarded
  exact (lower_post_public_read_facts state ep plan lowered scope noPagedMapWrites
    readSpec member).2
    guard guarded

/-- An indexed guarded Cell read in the scoped source fragment has the exact
descriptor emitted by accepted production lowering, after the public-input
read prefix. -/
theorem lower_readCell_descriptor
    (state : List StateDecl) (entry : Entrypoint) (plan : Impact.Plan)
    (index : Nat) (condition : Expr .bool) (name destination : String) (ty : Ty)
    (accepted : Impact.lower state entry = .ok plan)
    (scope : GuardedScalarReadEffects entry.effectGuards entry.effects.zipIdx)
    (noPagedMapWrites : ∀ inputPlan,
      Impact.publicInputPlan entry.circuit.inputs
        {pagedBindings := entry.pagedBindings} = .ok inputPlan →
      MapWriteTargetsDisjoint inputPlan.pagedBindings entry.effects)
    (member : (Effect.readCell name destination ty, index) ∈ entry.effects.zipIdx)
    (sourceGuard : entry.effectGuardAt index = some condition) :
    ∃ read : Impact.Read,
      read ∈ plan.reads.drop (Impact.publicInputReadCount entry.circuit.inputs) ∧
      read.name = destination ∧ read.ty = ty ∧ read.guard = some condition := by
  obtain ⟨_, inputPlan, _, prefixAccepted, trace⟩ :=
    GenericStateAdmissionPrefix.lower_guarded_effect_trace state entry plan accepted
  have noPagedIndexed := entry_noPagedMapWriteItems entry inputPlan prefixAccepted noPagedMapWrites
  have exactGuard : entry.effectGuards[index]?.getD none = some condition := by
    simpa [Entrypoint.effectGuardAt] using sourceGuard
  let target : Effect × Nat := (Effect.readCell name destination ty, index)
  have selected : ∀ before next,
      Impact.appendEffectWithActivity state target.1 (some condition) before = .ok next →
      ∃ read : Impact.Read, next.reads = before.reads ++ [read] ∧
        read.name = destination ∧ read.ty = ty ∧ read.guard = some condition := by
    intro before next step
    obtain ⟨_, _, read, readName, readTy, readGuard, readsShape, _, _⟩ :=
      GuardedEffectPrefix.appendEffectWithActivity_readCell_provenance
        state name destination ty condition before next step
    exact ⟨read, readsShape, readName, readTy, readGuard⟩
  obtain ⟨beforeTarget, suffix, read, readsShape, descriptor⟩ :=
    guardedTrace_read_descriptor state entry.effectGuards entry.effects.zipIdx
      inputPlan plan _ scope noPagedIndexed trace target condition
      (fun read => read.name = destination ∧ read.ty = ty ∧
        read.guard = some condition) member exactGuard selected
  rcases descriptor with ⟨readName, readTy, readGuard⟩
  have inEffectSuffix := descriptor_mem_after_public_prefix readsShape
  have inputCount := GenericStateAdmissionPrefix.publicInputPlan_readCount_from
    entry.circuit.inputs {pagedBindings := entry.pagedBindings} inputPlan rfl prefixAccepted
  rw [inputCount] at inEffectSuffix
  exact ⟨read, inEffectSuffix, readName, readTy, readGuard⟩

/-- An indexed guarded plain Map read in the scoped source fragment has the
exact descriptor emitted by accepted production lowering, after the
public-input read prefix. -/
theorem lower_readMap_descriptor
    (state : List StateDecl) (entry : Entrypoint) (plan : Impact.Plan)
    (index : Nat) (condition : Expr .bool) (name destination : String)
    (keyTy valueTy : Ty) (key : Expr keyTy)
    (accepted : Impact.lower state entry = .ok plan)
    (scope : GuardedScalarReadEffects entry.effectGuards entry.effects.zipIdx)
    (noPagedMapWrites : ∀ inputPlan,
      Impact.publicInputPlan entry.circuit.inputs
        {pagedBindings := entry.pagedBindings} = .ok inputPlan →
      MapWriteTargetsDisjoint inputPlan.pagedBindings entry.effects)
    (member : (Effect.readMap name destination keyTy valueTy key, index) ∈
      entry.effects.zipIdx)
    (sourceGuard : entry.effectGuardAt index = some condition) :
    ∃ read : Impact.Read,
      read ∈ plan.reads.drop (Impact.publicInputReadCount entry.circuit.inputs) ∧
      read.name = destination ∧ read.ty = valueTy ∧ read.guard = some condition := by
  obtain ⟨_, inputPlan, _, prefixAccepted, trace⟩ :=
    GenericStateAdmissionPrefix.lower_guarded_effect_trace state entry plan accepted
  have noPagedIndexed := entry_noPagedMapWriteItems entry inputPlan prefixAccepted noPagedMapWrites
  have exactGuard : entry.effectGuards[index]?.getD none = some condition := by
    simpa [Entrypoint.effectGuardAt] using sourceGuard
  let target : Effect × Nat := (Effect.readMap name destination keyTy valueTy key, index)
  have selected : ∀ before next,
      Impact.appendEffectWithActivity state target.1 (some condition) before = .ok next →
      ∃ read : Impact.Read, next.reads = before.reads ++ [read] ∧
        read.name = destination ∧ read.ty = valueTy ∧ read.guard = some condition := by
    intro before next step
    have readsShape := GuardedEffectPrefix.appendEffectWithActivity_readMap_read_suffix
      state name destination keyTy valueTy key condition before next step
    exact ⟨{name := destination, ty := valueTy, guard := some condition},
      readsShape, rfl, rfl, rfl⟩
  obtain ⟨beforeTarget, suffix, read, readsShape, descriptor⟩ :=
    guardedTrace_read_descriptor state entry.effectGuards entry.effects.zipIdx
      inputPlan plan _ scope noPagedIndexed trace target condition
      (fun read => read.name = destination ∧ read.ty = valueTy ∧
        read.guard = some condition) member exactGuard selected
  rcases descriptor with ⟨readName, readTy, readGuard⟩
  have inEffectSuffix := descriptor_mem_after_public_prefix readsShape
  have inputCount := GenericStateAdmissionPrefix.publicInputPlan_readCount_from
    entry.circuit.inputs {pagedBindings := entry.pagedBindings} inputPlan rfl prefixAccepted
  rw [inputCount] at inEffectSuffix
  exact ⟨read, inEffectSuffix, readName, readTy, readGuard⟩

end Noctium.Verification.GuardedReadDescriptorTrace
