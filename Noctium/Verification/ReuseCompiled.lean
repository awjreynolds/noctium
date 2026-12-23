import Noctium.Verification.ReuseExact
import Noctium.Verification.ReuseFingerprint

/-! Cache hits in accepted circuits and ledger calls. -/
namespace Noctium.Verification.ReuseCompiled

open Lean Noctium.Backend Zkir ScalarLowering ReuseSemantics ReuseCache ReuseKeys ReuseTrace
  ReuseReroute ReuseLowering ReuseProgram ReuseExact ReuseFingerprint

/-- Both programs accept the same source inputs and show the same input stream,
transcript and returned values. The first half is the security direction. -/
structure SameBehavior (evaluate : Evaluator) (shared apart : List Json) : Prop where
  sound : ∀ values, Accepts evaluate values shared → ∃ extended,
    Accepts evaluate extended apart ∧ (∀ name, ¬ Named name → extended name = values name) ∧
      observations extended apart = observations values shared
  complete : ∀ values, Accepts evaluate values apart →
    Accepts evaluate values shared ∧ observations values shared = observations values apart

theorem unshares_same {shared apart : List Json} (steps : Unshares shared apart)
    (evaluate : Evaluator) : SameBehavior evaluate shared apart :=
  ⟨fun _ accepted => steps.forward accepted, fun _ accepted => steps.backward accepted⟩

section Fab

open_lowering fabHashAlignmentAtoms bytesAlignmentAtom
open_source validateFabHashLayoutUsing

private theorem layout_checked {limit : Nat}
    {fields : Types.Layout → Except String (List (String × Types.Layout))}
    {environment : Types.CompositeEnv} {type : Types.CompositeType} {values : List (Sigma Expr)}
    {compiled : Types.Layout}
    (accepted : validateFabHashLayoutUsing limit fields environment type values = .ok compiled) :
    ∃ checked, Types.checkedExpansion Types.defaultLimits environment type = .ok checked ∧
      compiled = checked.value := by
  unfold validateFabHashLayoutUsing at accepted
  obtain ⟨checked, layout, accepted⟩ := bind_ok.mp accepted
  cases expanded : Types.checkedExpansion Types.defaultLimits environment type with
  | error => simp [expanded, Except.mapError] at layout
  | ok other =>
    simp only [expanded, Except.mapError, Except.ok.injEq] at layout
    subst layout
    obtain ⟨_, _, accepted⟩ := bind_ok.mp accepted
    obtain ⟨_, _, accepted⟩ := bind_ok.mp (required (required accepted))
    exact ⟨_, rfl, (Except.ok.inj accepted).symm⟩

/-- What the compiler computes for a composite hash or commitment whose type has
the fingerprint in `name`. -/
inductive Aligned : String → Json → Prop
  | hash {environment : Types.CompositeEnv} {type : Types.CompositeType}
      {values : List (Sigma Expr)} {compiled : Types.Layout}
      {fields : List (String × Types.Layout)}
      (valid : validateFabHashLayout environment type values = .ok compiled)
      (flat : fabHashLayoutFields compiled = .ok fields) :
      Aligned ("fab:" ++ type.fingerprint environment)
        (Json.arr (fields.flatMap fun field => fabHashAlignmentAtoms field.2).toArray)
  | commit {environment : Types.CompositeEnv} {type : Types.CompositeType}
      {values : List (Sigma Expr)} {compiled : Types.Layout}
      {fields : List (String × Types.Layout)}
      (valid : validateFabCommitLayout environment type values = .ok compiled)
      (flat : fabCommitHashLayoutFields compiled = .ok fields) :
      Aligned ("fab-commit:" ++ type.fingerprint environment)
        (Json.arr (#[bytesAlignmentAtom 32] ++
          (fields.flatMap fun field => fabHashAlignmentAtoms field.2).toArray))

private theorem layouts_equal {limit other : Nat}
    {fields others : Types.Layout → Except String (List (String × Types.Layout))}
    {left right : Types.CompositeEnv} {first second : Types.CompositeType}
    {values more : List (Sigma Expr)} {one two : Types.Layout}
    (same : first.fingerprint left = second.fingerprint right)
    (start : validateFabHashLayoutUsing limit fields left first values = .ok one)
    (finish : validateFabHashLayoutUsing other others right second more = .ok two) : one = two := by
  obtain ⟨_, expanded, rfl⟩ := layout_checked start
  obtain ⟨_, again, rfl⟩ := layout_checked finish
  exact fingerprint_layout same expanded again

/-- Two composite types never share a fingerprint and differ in alignment. -/
theorem aligned_unique {name : String} {first second : Json} (one : Aligned name first)
    (two : Aligned name second) : first = second := by
  have apart : ∀ left right : String, "fab:" ++ left ≠ "fab-commit:" ++ right := by
    intro left right equal
    have spelled := congrArg (fun text : String => text.toList[3]?) equal
    simp [String.toList_append] at spelled
  generalize same : name = other at two
  cases one with
  | hash valid flat =>
    cases two with
    | hash again others =>
      have print := String.append_right_inj _ |>.mp same
      cases layouts_equal print valid again
      cases Except.ok.inj (flat.symm.trans others)
      rfl
    | commit => exact absurd same (apart _ _)
  | commit valid flat =>
    cases two with
    | hash => exact absurd same.symm (apart _ _)
    | commit again others =>
      have print := String.append_right_inj _ |>.mp same
      cases layouts_equal print valid again
      cases Except.ok.inj (flat.symm.trans others)
      rfl

open Classical in
/-- The alignment each fingerprint stands for. -/
noncomputable def fabLayout (name : String) : Json :=
  if known : ∃ alignment, Aligned name alignment then known.choose else Json.null

theorem fabLayouts : FabLayouts fabLayout := by
  have reads : ∀ {name alignment}, Aligned name alignment → fabLayout name = alignment := by
    intro name alignment aligned
    have known : ∃ alignment, Aligned name alignment := ⟨_, aligned⟩
    unfold fabLayout
    rw [dite_eq_left known]
    exact aligned_unique known.choose_spec aligned
  exact ⟨fun _ _ _ _ _ valid flat => reads (.hash valid flat),
    fun _ _ _ _ _ valid flat => reads (.commit valid flat)⟩

end Fab

/-- What a hit on `key` at `state` returned, compared with a miss there. `final`
is the finished lowering. The miss emits `copies` under names the allocator has
not used, and any later operand may read them instead of the cached names. -/
def HitExact (layout : String → Json) (state final : LowerState) (key : Zkir.ExpressionKey)
    (out : String) : Prop :=
  ∃ (olds : List Nat) (after : List Json),
    (olds[position key]?).map freshName = some out ∧
    final.instructions.toList = state.instructions.toList ++ after ∧
    ∀ {copies later : List Json} {made news : List Nat},
      Emission layout key copies made news → news.length = olds.length → made.Nodup →
      (∀ new ∈ made, final.next ≤ new) → Each (Rerouted (olds.zip news)) after later →
      ∀ evaluate, SameBehavior evaluate final.instructions.toList
        (state.instructions.toList ++ copies ++ later)

/-- Every cached name at a traced state is exact in the finished program. -/
theorem hit_exact {layout : String → Json} {state final : LowerState}
    {key : Zkir.ExpressionKey} {out : String} (start : Traced layout state)
    (finish : Traced layout final) (grows : Grows state final) (clean : ¬ Rejected final)
    (member : (key, out) ∈ state.expressions) : HitExact layout state final key out := by
  have justified := (start.cache.resolve_left fun rejected => clean (rejected.grows grows))
    key out member
  obtain ⟨olds, place, undo⟩ := hit_unshares justified (start.results key out member).named
  obtain ⟨after, rows⟩ := grows.rows
  refine ⟨olds, after, place, rows, fun miss length nodup unused moved evaluate => ?_⟩
  rw [rows]
  exact unshares_same (undo miss length nodup (fun raw inside new made shown =>
    finish.rows raw (rows ▸ inside) _ shown new (unused new made) rfl) moved) evaluate

/-- The native validator refuses the row that marks a rejected source. -/
theorem validated_clean {expected : Native.Expected} {program : Json} {state : LowerState}
    (accepted : Native.validate expected program = .ok ())
    (rows : Native.arrayField program "instructions" = .ok state.instructions) :
    ¬ Rejected state := by
  rintro ⟨message, member⟩
  obtain ⟨before, next, valid⟩ : ∃ before next, Native.validateInstruction expected before
      (instruction "noctium_invalid_lowering" [("message", toJson message)]) = .ok next := by
    unfold Native.validate at accepted
    simp only [bind_ok] at accepted
    rcases accepted with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, instructions, parsed, _,
      _,
      _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, trace, _⟩
    have same : instructions = state.instructions := Except.ok.inj (parsed.symm.trans rows)
    refine Native.validateInstructionLoop_checks trace _ ?_
    rw [same]
    simpa using member
  unfold Native.validateInstruction at valid
  obtain ⟨opcode, read, valid⟩ := bind_ok.mp valid
  obtain ⟨_, supported, _⟩ := bind_ok.mp valid
  have named : opcode = "noctium_invalid_lowering" := by
    have found : field (instruction "noctium_invalid_lowering" [("message", toJson message)]) "op" =
        some (toJson "noctium_invalid_lowering") := by
      unfold instruction
      rw [field_mkObj]
      simp
    obtain ⟨value, held, text⟩ := bind_ok.mp read
    rw [field, held] at found
    cases Option.some.inj found
    exact (Except.ok.inj text).symm
  subst named
  have refused : Native.requireInstruction "noctium_invalid_lowering" =
      .error "unknown native instruction 'noctium_invalid_lowering'" := by
    simp [Native.requireInstruction, Native.instructionSupport]
    rfl
  rw [refused] at supported
  cases supported

/-- `state` is an earlier point of the lowering that ended at `final`. Entries
are never dropped, so `final` itself covers every entry any hit used. -/
structure Earlier (layout : String → Json) (state final : LowerState) : Prop where
  traced : Traced layout state
  grows : Grows state final

private theorem compiled_exact {layout : String → Json} {operation : StateM LowerState Unit}
    (keeps : Keeps True layout [] operation) (clean : ¬ Rejected (operation.run {}).2) :
    Earlier layout (operation.run {}).2 (operation.run {}).2 ∧
      ∀ {state : LowerState} {key : Zkir.ExpressionKey} {out : String},
        Earlier layout state (operation.run {}).2 → (key, out) ∈ state.expressions →
          HitExact layout state (operation.run {}).2 key out := by
  unfold Keeps at keeps
  have finish := (keeps {} (Traced.empty layout) (.inr trivial) (by simp)).1
  exact ⟨⟨finish, Grows.refl _⟩, fun earlier member =>
    hit_exact earlier.traced finish earlier.grows clean member⟩

/-- Every cached name in an accepted circuit is exact. -/
theorem circuit_reuse_exact {circuit : Circuit} {program : Json}
    (accepted : lowerCircuit circuit = .ok program) :
    let final := ((lowerBody (Passes.pruneCircuit circuit)).run {}).2
    Native.arrayField program "instructions" = .ok final.instructions ∧
      Earlier fabLayout final final ∧
      ∀ {state : LowerState} {key : Zkir.ExpressionKey} {out : String},
        Earlier fabLayout state final → (key, out) ∈ state.expressions →
          HitExact fabLayout state final key out := by
  have rows := lowerCircuit_instructions circuit program accepted
  obtain ⟨expected, _, valid⟩ := lowerCircuit_validated circuit program accepted
  exact ⟨rows, compiled_exact (keeps_body fabLayouts _) (validated_clean valid rows)⟩

/-- Every cached name in an accepted ledger call is exact. -/
theorem entrypoint_reuse_exact {state : List StateDecl} {entry : Entrypoint} {program : Json}
    (accepted : lowerEntrypoint state entry = .ok program) :
    ∃ plan, Impact.lower state (Passes.pruneEntrypoint entry) = .ok plan ∧
      let final := ((lowerEntrypointBody (Passes.pruneEntrypoint entry) plan).run {}).2
      Native.arrayField program "instructions" = .ok final.instructions ∧
        Earlier fabLayout final final ∧
        ∀ {state : LowerState} {key : Zkir.ExpressionKey} {out : String},
          Earlier fabLayout state final → (key, out) ∈ state.expressions →
            HitExact fabLayout state final key out := by
  obtain ⟨plan, expected, planned, _, valid, rows⟩ :=
    lowerEntrypoint_validation_and_instructions state entry program accepted
  exact ⟨plan, planned, rows, compiled_exact (keeps_entrypointBody fabLayouts _ plan)
    (validated_clean valid rows)⟩

end Noctium.Verification.ReuseCompiled
