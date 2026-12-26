import Noctium.Verification.GenericStateEffectValidation
import Noctium.Verification.ReuseNarrow
import Noctium.Verification.ReuseProgram
import Noctium.Verification.ReuseWhole

/-! Where an accepted program lowers its expressions, and what the packing and
byte leaf reuse there means in the shipped artifact. -/
namespace Noctium.Verification.ReuseSites

open Noctium (bytesChunkCount bytesChunkWidth)
open Lean Noctium.Backend Zkir ScalarLowering ReuseSemantics ReuseCache ReuseKeys ReuseTrace
  ReuseHelpers ReuseTactic ReuseLowering ReuseProgram ReuseFrame ReuseFingerprint ReuseRuns
  ReuseLeaves ReuseReroute ReuseBounds ReuseNarrow ReuseSplice ReuseWhole ReuseShipped
  ReusePacking ReuseChunks

open ReuseCompiled (fabLayout fabLayouts)
open ShippedRewrites (rewrittenRows)

open_lowering lowerInputRead lowerInputRequirement lowerInputRequirements lowerInputReads
  insertAlias insertByteAlias lowerBytes rejectLowering packBytes lowerFixedSlice lowerFixedConcat
  lowerFixedByteAt lowerReversedBytes32ByteAt lowerFixedReverse encodeForeign
  lowerJubjubScalarFromNative lowerJubjubScalarToNative
open_native_meaning byteChunkRequirements

variable {layout : String → Json}

section Inputs

still_helper still_inputRead lowerInputRead a b c d
still_helper still_inputReads lowerInputReads a b c
still_helper still_bindPublic bindPublic a

theorem still_requirements (op : String) (raw : _root_.Bool) :
    ∀ specs, Still (lowerInputRequirements op raw specs)
  | [] => still_pure _
  | spec :: rest => by
    unfold lowerInputRequirements lowerInputRequirement
    refine still_bind (still_bind (still_inputRead _ _ _ _) fun _ => still_constrainType _ _)
      fun _ => ?_
    exact still_requirements op raw rest

/-- Each required byte input is range checked. -/
theorem small_requirements (op : String) (raw : _root_.Bool) :
    ∀ {specs : List Native.InputRequirement} {state : LowerState}, Traced layout state →
      (∀ spec ∈ specs, External spec.identifier) → ∀ spec ∈ specs, ∀ maximum, maximum ≤ 255 →
        spec.ty = .uint maximum →
        Small ((lowerInputRequirements op raw specs).run state).2 spec.identifier
  | [], _, _, _, _, member => nomatch member
  | first :: rest, state, traced, external, spec, member => by
    intro maximum narrow typed
    have head : Keeps True layout [] (lowerInputRequirement op raw first) := by
      unfold lowerInputRequirement
      refine Keeps.bind (keeps_inputRead _ _ _ _ (external first (by simp))) fun _ =>
        (keeps_constrainType _ _).weaken fun text member => ?_
      rw [List.mem_singleton.mp member]
      exact .inr (external first (by simp)).below
    have middle := (head.at state traced (.inr trivial) (by simp)).1
    have others := fun other member => external other (List.mem_cons_of_mem first member)
    unfold lowerInputRequirements
    rcases List.mem_cons.mp member with rfl | later
    · have grows := ((keeps_requirements (clean := True) (inputs := []) op raw rest others).at _
        middle (.inr trivial) (by simp)).2.1
      refine Small.grows ?_ grows
      unfold lowerInputRequirement
      rw [typed]
      exact small_constrained narrow _ _
    · exact small_requirements op raw middle others spec later maximum narrow typed

/-- Each required chunk is range checked to its width. -/
theorem known_requirements (op : String) (raw : _root_.Bool) {evaluate : Evaluator}
    {limit : Nat} (sizes : Sizes evaluate limit) :
    ∀ {specs : List Native.InputRequirement} {state : LowerState}, Traced layout state →
      (∀ spec ∈ specs, External spec.identifier) → ∀ spec ∈ specs, ∀ width, 0 < width →
        width ≤ 31 → spec.ty = .uint (2 ^ (8 * width) - 1) →
        Known evaluate ((lowerInputRequirements op raw specs).run state).2 [spec.identifier]
          fun found => ∃ x, x < 256 ^ width ∧ found = [.native x]
  | [], _, _, _, _, member => nomatch member
  | first :: rest, state, traced, external, spec, member => by
    intro width some_ fits typed
    have head : Keeps True layout [] (lowerInputRequirement op raw first) := by
      unfold lowerInputRequirement
      refine Keeps.bind (keeps_inputRead _ _ _ _ (external first (by simp))) fun _ =>
        (keeps_constrainType _ _).weaken fun text member => ?_
      rw [List.mem_singleton.mp member]
      exact .inr (external first (by simp)).below
    have middle := (head.at state traced (.inr trivial) (by simp)).1
    have others := fun other member => external other (List.mem_cons_of_mem first member)
    unfold lowerInputRequirements
    rcases List.mem_cons.mp member with rfl | later
    · have grows := ((keeps_requirements (clean := True) (inputs := []) op raw rest others).at _
        middle (.inr trivial) (by simp)).2.1
      refine Known.grows ?_ grows
      unfold lowerInputRequirement
      rw [typed]
      exact known_constrained some_ fits _ _ sizes
    · exact known_requirements op raw sizes middle others spec later width some_ fits typed

/-- A chunked byte input holds one byte string, lowest chunk first. -/
theorem whole_requirements (op : String) (raw : _root_.Bool) {length : Nat}
    {specs : List Native.InputRequirement} {state : LowerState} (traced : Traced layout state)
    (external : ∀ spec ∈ specs, External spec.identifier)
    (count : specs.length = bytesChunkCount length)
    (widths : ∀ index (inside : index < specs.length),
      specs[index].ty = .uint (2 ^ (8 * bytesChunkWidth length (specs.length - 1 - index)) - 1)) :
    Whole ((lowerInputRequirements op raw specs).run state).2 length
      {values := (specs.map (·.identifier)).reverse, packed := true} := by
  refine whole_chunks (by simp [count]) fun index inside evaluate limit sizes => ?_
  have place : index < specs.length := by simpa using inside
  have other : specs.length - 1 - index < specs.length := by omega
  have back : specs.length - 1 - (specs.length - 1 - index) = index := by omega
  have typed := widths _ other
  rw [back] at typed
  have wide : 0 < bytesChunkWidth length index ∧ bytesChunkWidth length index ≤ 31 := by
    simp only [bytesChunkCount, bytesChunkWidth] at count ⊢
    omega
  simp only [List.getElem_reverse, List.getElem_map, List.length_map]
  exact known_requirements op raw sizes traced external _ (List.getElem_mem other) _ wide.1 wide.2
    typed

/-- The checks of a chunked byte input, highest chunk first. -/
theorem whole_chunkRequirements (op : String) (raw : _root_.Bool) (input : Input) {length : Nat}
    {names : List String} {state : LowerState} (traced : Traced layout state)
    (external : ∀ text ∈ names, External text) (count : names.length = bytesChunkCount length) :
    let specs := byteChunkRequirements input length names
    Whole ((lowerInputRequirements op raw specs).run state).2 length
      {values := (specs.map (·.identifier)).reverse, packed := true} := by
  have long : (byteChunkRequirements input length names).length = names.length := by
    simp [byteChunkRequirements]
  refine whole_requirements op raw traced (fun spec member => external _ ?_) (long.trans count)
    fun index inside => ?_
  · rw [← byteChunkRequirements_identifiers input length names]
    exact List.mem_map_of_mem member
  · rw [long]
    simp [byteChunkRequirements]

/-- What lowering one input adds to the scope. -/
structure Entered (input : Input) (before after : LowerState) : Prop where
  aliases : after.aliases = before.aliases ∨
    (∃ text, after.aliases = (input.name, text) :: before.aliases) ∧
      input.ty ≠ .bool ∧ ∀ maximum, input.ty ≠ .uint maximum
  typed : Typed input.ty ("%input_" ++ input.name) after
  bytes : (after.byteAliases = before.byteAliases ∧ ∀ length, input.ty ≠ .bytes length) ∨
    ∃ value, after.byteAliases = (input.name, value) :: before.byteAliases ∧
      ∀ length, input.ty = .bytes length → Holds after length value

theorem Entered.later {input : Input} {before middle after : LowerState}
    (entered : Entered input before middle) (grows : Grows middle after)
    (still : after.aliases = middle.aliases ∧ after.byteAliases = middle.byteAliases) :
    Entered input before after where
  aliases := by rw [still.1]; exact entered.aliases
  typed := entered.typed.grows grows
  bytes := by
    rw [still.2]
    exact entered.bytes.imp_right fun ⟨value, same, holds⟩ =>
      ⟨value, same, fun length typed => (holds length typed).grows grows⟩

/-- Steps that leave the scope alone enter an input that is not an unsigned
value, a Boolean or a byte string. -/
theorem entered_plain {input : Input} {before after : LowerState}
    (still : after.aliases = before.aliases ∧ after.byteAliases = before.byteAliases)
    (scalar : ∀ maximum, input.ty ≠ .uint maximum) (bool : input.ty ≠ .bool)
    (bytes : ∀ length, input.ty ≠ .bytes length) : Entered input before after :=
  ⟨.inl still.1, .silent ⟨scalar, bool⟩, .inl ⟨still.2, bytes⟩⟩

/-- The operation ends by naming one result `name`. -/
def Names (name : String) (operation : StateM LowerState Unit) : Prop :=
  ∀ state, (∃ text, (operation.run state).2.aliases = (name, text) :: state.aliases) ∧
    (operation.run state).2.byteAliases = state.byteAliases

theorem names_insert (name text : String) : Names name (insertAlias name text) :=
  fun _ => ⟨⟨text, rfl⟩, rfl⟩

theorem names_bind {name : String} {first : StateM LowerState α}
    {next : α → StateM LowerState Unit} (head : Still first)
    (tail : ∀ value, Names name (next value)) :
    Names name (first >>= next) := fun state => by
  obtain ⟨⟨text, same⟩, bytes⟩ := tail (first.run state).1 (first.run state).2
  exact ⟨⟨text, same.trans (congrArg _ (head state).1)⟩, bytes.trans (head state).2⟩

theorem entered_named {input : Input} {operation : StateM LowerState Unit}
    (names : Names input.name operation) (scalar : ∀ maximum, input.ty ≠ .uint maximum)
    (bool : input.ty ≠ .bool) (bytes : ∀ length, input.ty ≠ .bytes length) (state : LowerState) :
    Entered input state (operation.run state).2 :=
  ⟨.inr ⟨(names state).1, bool, scalar⟩, .silent ⟨scalar, bool⟩, .inl ⟨(names state).2, bytes⟩⟩

theorem bit_constrained (value : String) (state : LowerState) :
    Bit ((constrainType .bool value).run state).2 value := by
  refine .inr (.checked ?_)
  show _ ∈ (state.instructions.push _).toList
  simp

theorem byteInput_entered (input : Input) (raw : _root_.Bool) {state : LowerState}
    (traced : Traced layout state) :
    Entered input state ((lowerByteInput input raw).run state).2 := by
  have requirement := fun raw specs =>
    still_requirements (if input.visibility == .«public» then "public_input" else "private_input")
      raw specs state
  have checked := fun (specs : List Native.InputRequirement) external => small_requirements
    (if input.visibility == .«public» then "public_input" else "private_input") false
    (specs := specs) traced external
  have external := requirements_external input
  obtain ⟨name, ty, visibility, span⟩ := input
  cases ty with
  | bytes length =>
    cases raw with
    | true =>
      simp only [lowerByteInput]
      obtain ⟨aliases, byteAliases⟩ :=
        requirement true
          (Native.Input.callArgumentRequirements ⟨name, .bytes length, visibility, span⟩)
      refine ⟨.inl aliases, .silent (by simp), .inr ⟨_, congrArg _ byteAliases, ?_⟩⟩
      intro width same
      cases same
      refine ⟨by simp [Leaves], whole_chunkRequirements _ _ _ traced
        (callArgumentIdentifiers_external _) ?_⟩
      simp [Input.callArgumentIdentifiers, bytesChunkCount]
    | false =>
      simp only [lowerByteInput]
      obtain ⟨aliases, byteAliases⟩ :=
        requirement false (Native.Input.requirements ⟨name, .bytes length, visibility, span⟩)
      refine ⟨.inl aliases, .silent (by simp), .inr ⟨_, congrArg _ byteAliases, ?_⟩⟩
      intro width same
      cases same
      cases packed : Input.packedBytes ⟨name, .bytes length, visibility, span⟩ length with
      | true =>
        refine ⟨by simp [Leaves], ?_⟩
        simp only [Native.Input.requirements, packed, ite_true]
        refine whole_chunkRequirements _ _ _ traced (nativeIdentifiers_external _) ?_
        simp only [Input.nativeIdentifiers, packed, ite_true, Input.byteProjectionIdentifiers]
        split <;> simp_all [bytesChunkCount]
      | false =>
        refine ⟨?leaves, whole_leaves rfl ?count ?leaves⟩
        case count => simp [Native.Input.requirements, packed]
        intro _ text member
        simp only [Bool.false_eq_true, ite_false] at member
        obtain ⟨spec, inside, rfl⟩ := List.mem_map.mp member
        refine checked _ external spec inside 255 (Nat.le_refl _) ?_
        simp only [Native.Input.requirements, packed, Bool.false_eq_true, ite_false] at inside
        obtain ⟨_, _, rfl⟩ := List.mem_map.mp inside
        rfl
  | uint maximum =>
    simp only [lowerByteInput]
    refine ⟨.inl ?_, .unsigned (fun narrow => small_constrained narrow _ _)
      fun width some_ fits bound => chunk_constrained some_ fits bound _ _, .inl ⟨?_, by simp⟩⟩
    · exact ((still_bind (still_inputRead _ _ _ _) fun _ => still_constrainType _ _) state).1
    · exact ((still_bind (still_inputRead _ _ _ _) fun _ => still_constrainType _ _) state).2
  | native =>
    simp only [lowerByteInput]
    exact entered_plain
      ((still_bind (still_inputRead _ _ _ _) fun _ => still_constrainType _ _) state)
      (by simp) (by simp) (by simp)
  | bool =>
    simp only [lowerByteInput]
    obtain ⟨aliases, byteAliases⟩ :=
      (still_bind (still_inputRead _ _ _ _) fun _ => still_constrainType _ _) state
    exact ⟨.inl aliases, .flag (bit_constrained _ _), .inl ⟨byteAliases, by simp⟩⟩
  | foreign | opaqueBytes | opaqueString =>
    simp only [lowerByteInput]
    exact entered_named (names_bind (still_inputRead _ _ _ _) fun _ => names_insert _ _)
      (by simp) (by simp) (by simp) state
  | jubjubScalar =>
    simp only [lowerByteInput]
    exact entered_named (names_bind (still_inputRead _ _ _ _) fun _ =>
      names_bind (still_lowerJubjubScalarFromNative _) fun _ =>
        names_bind (still_lowerJubjubScalarToNative _) fun _ =>
          names_bind (still_emit _ _) fun _ => names_insert _ _)
      (by simp) (by simp) (by simp) state
  | jubjubPoint =>
    simp only [lowerByteInput]
    exact entered_named (names_bind (still_inputReads _ _ _) fun _ =>
      names_bind (still_lowerPointFromCoordinates _ _) fun _ => names_insert _ _)
      (by simp) (by simp) (by simp) state

theorem circuitInput_entered (input : Input) {state : LowerState}
    (traced : Traced layout state) :
    Entered input state ((lowerCircuitInput input).run state).2 := by
  have first := byteInput_entered input false traced
  have middle := ((keeps_byteInput (clean := True) (inputs := []) input false).at state traced
    (.inr trivial) (by simp)).1
  have then_ : ∀ (rest : StateM LowerState Unit), Keeps True layout [] rest → Still rest →
      Entered input state ((lowerByteInput input false >>= fun _ => rest).run state).2 :=
    fun rest keeps still =>
      first.later (keeps.at _ middle (.inr trivial) (by simp)).2.1 (still _)
  have given : ∀ text ∈ input.nativeIdentifiers, text ∈ ([] : List String) ∨
      ∀ next, Below next text := fun text member =>
    .inr (nativeIdentifiers_external input text member).below
  have shown : ∀ values, Still (do for value in values do bindPublic [value]) := fun values => by
    still
  unfold lowerCircuitInput
  split
  · split
    · unfold lowerPublicFixedBytesInputPrefix
      split
      · exact then_ _ (by keep) (still_pure _)
      · exact then_ _ ((keeps_bindPublic _).weaken given) (still_bindPublic _)
      · exact then_ _ (by keep) (still_pure _)
    · unfold lowerPublicForeignInputPrefix
      refine then_ _ ?_ (still_bind (still_encodeForeign _ _) fun _ => shown _)
      refine Keeps.bind ((keeps_encodeForeign _ _).weaken fun text member => .inr ?_) fun values =>
        (keeps_bindEach values).weaken fun text member => .inl (List.mem_append_left _ member)
      rw [List.mem_singleton.mp member]
      exact fun next => Below.source next _
    · exact then_ _ ((keeps_bindEach _).weaken given) (shown _)
  · exact first

/-- The inputs lowered so far, by name. -/
structure Lowered (done : List Input) (state : LowerState) : Prop where
  names : ∀ name text, (name, text) ∈ state.aliases → name ∈ done.map (·.name)
  typed : ∀ input ∈ done, Typed input.ty
    ((state.aliases.lookup input.name).getD ("%input_" ++ input.name)) state
  bytes : ∀ input ∈ done, ∀ length, input.ty = .bytes length → ∀ value,
    state.byteAliases.lookup input.name = some value → Holds state length value

private theorem lookup_absent {α : Type} {entries : List (String × α)} {name : String}
    (absent : ∀ found, (name, found) ∉ entries) : entries.lookup name = none := by
  cases hit : entries.lookup name with
  | none => rfl
  | some found => exact absurd (ScalarValidationMeaning.lookup_member hit) (absent found)

theorem Lowered.next {done : List Input} {input : Input} {before after : LowerState}
    (lowered : Lowered done before) (entered : Entered input before after)
    (grows : Grows before after) (new : input.name ∉ done.map (·.name)) :
    Lowered (done ++ [input]) after := by
  have other : ∀ old ∈ done, (old.name == input.name) = false := by
    intro old member
    simp only [beq_eq_false_iff_ne]
    exact fun same => new (same ▸ List.mem_map_of_mem member)
  have kept : ∀ old ∈ done, after.aliases.lookup old.name = before.aliases.lookup old.name := by
    intro old member
    rcases entered.aliases with same | ⟨⟨text, same⟩, _⟩
    · rw [same]
    · rw [same]
      simp only [List.lookup, other old member]
  refine ⟨?_, ?_, ?_⟩
  · intro name text member
    rw [List.map_append, List.mem_append]
    rcases entered.aliases with same | ⟨⟨text, same⟩, _⟩
    · exact .inl (lowered.names name _ (same ▸ member))
    · rw [same] at member
      rcases List.mem_cons.mp member with here | old
      · cases here; exact .inr (by simp)
      · exact .inl (lowered.names name _ old)
  · intro found member
    rcases List.mem_append.mp member with old | here
    · rw [kept found old]
      exact (lowered.typed found old).grows grows
    · cases List.mem_singleton.mp here
      rcases entered.aliases with same | ⟨_, bool, scalar⟩
      · rw [same, lookup_absent fun text member => new (lowered.names _ text member)]
        exact entered.typed
      · exact .silent ⟨scalar, bool⟩
  · intro found member length typed value held
    rcases List.mem_append.mp member with old | here
    · rcases entered.bytes with ⟨same, _⟩ | ⟨_, same, _⟩
      · exact (lowered.bytes found old length typed value (same ▸ held)).grows grows
      · rw [same] at held
        simp only [List.lookup, other found old] at held
        exact (lowered.bytes found old length typed value held).grows grows
    · cases List.mem_singleton.mp here
      rcases entered.bytes with ⟨_, different⟩ | ⟨_, same, holds⟩
      · exact absurd typed (different length)
      · rw [same] at held
        simp only [List.lookup, beq_self_eq_true, Option.some.injEq] at held
        exact held ▸ holds length typed

/-- The type environment an accepted program gives its expressions. -/
def types (inputs : List Input) : TypeEnv := inputs.map fun input => (input.name, input.ty)

theorem Lowered.scoped {inputs : List Input} {state : LowerState}
    (lowered : Lowered inputs state) : Scoped (types inputs) state := by
  have find : ∀ {name : String} {ty : Ty}, (types inputs).lookup name = some ty →
      ∃ input ∈ inputs, input.name = name ∧ input.ty = ty := fun found => by
    obtain ⟨input, member, same⟩ :=
      List.mem_map.mp (ScalarValidationMeaning.lookup_member found)
    cases same
    exact ⟨input, member, rfl, rfl⟩
  refine ⟨?_, ?_⟩
  · intro name ty found
    obtain ⟨input, member, rfl, rfl⟩ := find found
    exact lowered.typed input member
  · intro name length value typed found
    obtain ⟨input, member, rfl, same⟩ := find typed
    exact lowered.bytes input member length same value found

/-- Lower a list of inputs, whatever each step is. -/
theorem lowered_inputs {step : Input → StateM LowerState Unit}
    (keeps : ∀ input, Keeps True layout [] (step input))
    (entered : ∀ input state, Traced layout state →
      Entered input state ((step input).run state).2) :
    ∀ {rest done : List Input} {state : LowerState}, Traced layout state → Lowered done state →
      ((done ++ rest).map (·.name)).Nodup →
      let after := ((do for input in rest do step input : StateM LowerState Unit).run state).2
      Traced layout after ∧ Lowered (done ++ rest) after
  | [], done, state, traced, lowered, _ => by simpa using ⟨traced, lowered⟩
  | input :: rest, done, state, traced, lowered, distinct => by
    obtain ⟨middle, grows, _⟩ := (keeps input).at state traced (.inr trivial) (by simp)
    have new : input.name ∉ done.map (·.name) := by
      rw [List.map_append, List.map_cons, List.nodup_append] at distinct
      exact fun member => distinct.2.2 _ member _ (by simp) rfl
    have result := lowered_inputs keeps entered (rest := rest) middle
      (lowered.next (entered input state traced) grows new) (by simpa using distinct)
    rw [List.append_assoc] at result
    have split : ((do for input in input :: rest do step input :
        StateM LowerState Unit).run state).2 = ((do for input in rest do step input :
          StateM LowerState Unit).run ((step input).run state).2).2 := by
      rw [List.forIn_cons]
      rfl
    rw [split]
    exact result

private theorem eraseDups_length : ∀ (names : List String), names.eraseDups.length ≤ names.length
  | [] => Nat.le_refl _
  | name :: rest => by
    rw [List.eraseDups_cons, List.length_cons, List.length_cons]
    exact Nat.succ_le_succ (Nat.le_trans (eraseDups_length _) (List.length_filter_le ..))
termination_by names => names.length
decreasing_by exact Nat.lt_succ_of_le (List.length_filter_le ..)

private theorem unique_nodup : ∀ {names : List String}, uniqueNames names = true → names.Nodup
  | [], _ => List.nodup_nil
  | name :: rest, unique => by
    simp only [uniqueNames, List.eraseDups_cons, List.length_cons, beq_iff_eq,
      Nat.add_right_cancel_iff] at unique
    have kept : (rest.filter fun other => !other == name).length = rest.length :=
      Nat.le_antisymm (List.length_filter_le ..) (unique ▸ eraseDups_length _)
    have all := List.length_filter_eq_length_iff.mp kept
    rw [List.filter_eq_self.mpr all] at unique
    refine List.nodup_cons.mpr ⟨fun member => ?_, unique_nodup (by simp [uniqueNames, unique])⟩
    simpa using all name member

end Inputs

section Program

/-- One expression of a program, lowered at `state` on the way to `final`. -/
structure Site (layout : String → Json) (env : TypeEnv) (final : LowerState) (value : Expr ty)
    (state : LowerState) : Prop where
  here : Here layout env state
  valid : ∃ caps, value.validate caps env = .ok ()
  grows : Grows ((lowerExpr value).run state).2 final

/-- A cast to a field element emits nothing, so its operand is lowered at the
same site. Bounded integers are returned through this cast. -/
theorem Site.uncast {env : TypeEnv} {final state : LowerState} {value : Expr ty}
    (site : Site layout env final (.cast .native value) state) :
    Site layout env final value state := by
  obtain ⟨here, ⟨caps, valid⟩, grows⟩ := site
  simp only [lowerExpr] at grows
  checked valid
  exact ⟨here, ⟨caps, valid.2.2.2⟩, grows⟩

/-- Every source condition is lowered at a site. -/
theorem constraint_sites (fab : FabLayouts layout) {caps : Capabilities} {env : TypeEnv}
    {span : SourceSpan} : ∀ {conditions : List (Expr .bool)} {state final : LowerState},
    Here layout env state → validateConstraints caps env span conditions = .ok () →
    Grows ((lowerConstraints conditions).run state).2 final →
      Here layout env ((lowerConstraints conditions).run state).2 ∧
        ∀ condition ∈ conditions, ∃ state, Site layout env final condition state
  | [], state, final, here, _, _ => ⟨here, by simp⟩
  | condition :: rest, state, final, here, valid, grows => by
    have split : ((lowerConstraints (condition :: rest)).run state).2 =
        ((lowerConstraints rest).run ((emit "assert" [("cond", toJson
          ((lowerExpr condition).run state).1)]).run ((lowerExpr condition).run state).2).2).2 := by
      unfold lowerConstraints
      rw [List.forIn_cons]
      rfl
    rw [split] at grows ⊢
    obtain ⟨middle, _, below⟩ := here.step (keeps_lowerExpr fab condition) (still_lowerExpr _)
    have next := middle.asserted (below _ (List.mem_singleton_self _))
    cases checked : condition.validate caps env with
    | error message => simp [validateConstraints, checked] at valid
    | ok _ =>
      simp only [validateConstraints, checked] at valid
      obtain ⟨last, others⟩ := constraint_sites fab next valid grows
      have rows : Grows ((lowerExpr condition).run state).2 final :=
        (grows_push _ (Nat.le_refl _) fun _ member => member).trans
          (((keeps_constraints (inputs := []) fab rest).at _ next.traced (.inr trivial)
            (by simp)).2.1.trans grows)
      exact ⟨last, fun found member => (List.mem_cons.mp member).elim
        (fun same => same ▸ ⟨state, here, ⟨caps, checked⟩, rows⟩) (others found)⟩

/-- Every field of a valid returned value is a valid expression. -/
theorem return_fields (caps : Capabilities) (jubjub : caps.jubjub = true)
    (foreign_ : caps.foreignValues = true) {env : TypeEnv} : ∀ {ty : Ty} (value : Expr ty),
    value.validate caps env = .ok () → ∀ field ∈ value.nativeCallFields,
      field.validate caps env = .ok () := by
  intro ty value valid field member
  have native : Ty.validate caps .native = .ok () := rfl
  cases ty <;> simp only [Expr.nativeCallFields, List.mem_cons, List.not_mem_nil, or_false,
    List.mem_map, List.mem_range] at member
  case bytes length =>
    obtain ⟨index, inside, rfl⟩ := member
    simp [Expr.validate, valid, inside, bind, Except.bind, pure, Except.pure]
  case foreign kind =>
    obtain ⟨index, inside, rfl⟩ := member
    simp [Expr.validate, valid, inside, foreign_, bind, Except.bind, pure, Except.pure]
  case jubjubPoint =>
    rcases member with rfl | rfl <;>
      simp [Expr.validate, valid, jubjub, bind, Except.bind, pure, Except.pure]
  all_goals
    subst member
    first
    | exact valid
    | simp [Expr.validate, valid, native, jubjub, Ty.isBytes, Ty.isOpaqueBytes, Ty.isOpaqueString,
        Ty.isJubjub, Ty.isForeign, bind, Except.bind]

/-- Every field of a list of returned values is lowered at a site. -/
private theorem field_sites (fab : FabLayouts layout) {caps : Capabilities} {env : TypeEnv} :
    ∀ {fields : List (Expr .native)} {values : List String} {state final : LowerState},
    let lowered := (forIn fields values fun field accumulator => do
      let value ← lowerExpr field
      pure (ForInStep.yield (accumulator ++ [value])) : StateM LowerState (List String))
    Here layout env state → (∀ field ∈ fields, field.validate caps env = .ok ()) →
    Grows (lowered.run state).2 final →
      Here layout env (lowered.run state).2 ∧ Grows state (lowered.run state).2 ∧
        ∀ field ∈ fields, ∃ state, Site layout env final field state
  | [], _, state, _ => fun here _ _ => ⟨here, Grows.refl _, by simp⟩
  | field :: rest, values, state, final => by
    intro lowered here valid grows
    obtain ⟨middle, first, _⟩ := here.step (keeps_lowerExpr fab field) (still_lowerExpr _)
    have split : (lowered.run state).2 = ((forIn rest
        (values ++ [((lowerExpr field).run state).1]) fun field accumulator => do
          let value ← lowerExpr field
          pure (ForInStep.yield (accumulator ++ [value]) : ForInStep (List String)) :
          StateM LowerState (List String)).run ((lowerExpr field).run state).2).2 := by
      simp only [lowered, List.forIn_cons]
      rfl
    rw [split] at grows ⊢
    obtain ⟨last, more, others⟩ := field_sites fab middle
      (fun other member => valid other (List.mem_cons_of_mem _ member)) grows
    exact ⟨last, first.trans more, fun found member => (List.mem_cons.mp member).elim
      (fun same => same ▸ ⟨state, here, ⟨caps, valid field (by simp)⟩, more.trans grows⟩)
      (others found)⟩

/-- Every field of every returned value is lowered at a site. -/
theorem return_sites (fab : FabLayouts layout) {caps : Capabilities} (jubjub : caps.jubjub = true)
    (foreign_ : caps.foreignValues = true) {env : TypeEnv} :
    ∀ {outputs : List Output} {values : List String} {state final : LowerState},
    Here layout env state → (∀ output ∈ outputs, output.value.validate caps env = .ok ()) →
    Grows ((lowerReturnFieldsFrom outputs values).run state).2 final →
      Grows state ((lowerReturnFieldsFrom outputs values).run state).2 ∧
        ∀ output ∈ outputs, ∀ field ∈ output.value.nativeCallFields,
          ∃ state, Site layout env final field state
  | [], _, _, _ => fun _ _ _ => ⟨Grows.refl _, by simp⟩
  | output :: rest, values, state, final => by
    intro here valid grows
    have flight : Keeps True layout [] (lowerReturnPreflight output) ∧
        Still (lowerReturnPreflight output) := by
      unfold lowerReturnPreflight
      split
      · next _ value _ =>
        have shape : discard (lowerBytes value) = (do let _ ← lowerBytes value; pure ()) := rfl
        rw [shape]
        exact ⟨Keeps.bind (keeps_lowerBytes fab value) fun _ => by keep,
          still_bind (still_lowerBytes value) fun _ => still_pure _⟩
      · exact ⟨by keep, still_pure _⟩
    obtain ⟨start, early, _⟩ := here.step flight.1 flight.2
    let fields := (forIn output.value.nativeCallFields values fun field accumulator => do
      let value ← lowerExpr field
      pure (ForInStep.yield (accumulator ++ [value])) : StateM LowerState (List String))
    have split : ((lowerReturnFieldsFrom (output :: rest) values).run state).2 =
        ((lowerReturnFieldsFrom rest (fields.run
          ((lowerReturnPreflight output).run state).2).1).run
            (fields.run ((lowerReturnPreflight output).run state).2).2).2 := by
      unfold lowerReturnFieldsFrom
      rw [List.forIn_cons]
      rfl
    rw [split] at grows ⊢
    have inside := return_fields caps jubjub foreign_ output.value (valid output (by simp))
    have remaining := fun other member => valid other (List.mem_cons_of_mem output member)
    obtain ⟨middle, first, _⟩ := field_sites fab start inside (values := values) (Grows.refl _)
    obtain ⟨more, others⟩ := return_sites fab jubjub foreign_ (outputs := rest) middle remaining
      grows
    have own := (field_sites fab start inside (values := values) (more.trans grows)).2.2
    exact ⟨(early.trans first).trans more, fun found member field shown =>
      (List.mem_cons.mp member).elim (fun same => own field (same ▸ shown))
        fun later => others found later field shown⟩

private theorem bind_ok {ε α β : Type} {first : Except ε α} {next : α → Except ε β}
    {result : β} :
    (first >>= next) = .ok result ↔ ∃ value, first = .ok value ∧ next value = .ok result := by
  cases first <;> simp [Bind.bind, Except.bind]

private theorem loop_ok {ε α : Type} {items : List α} {step : α → Unit → Except ε (ForInStep Unit)}
    (yields : ∀ item result, step item ⟨⟩ = .ok result → result = .yield ⟨⟩)
    (loop : forIn items () step = .ok ()) :
    ∀ item ∈ items, step item ⟨⟩ = .ok (.yield ⟨⟩) := by
  induction items with
  | nil => simp
  | cons item rest ih =>
    rw [List.forIn_cons] at loop
    obtain ⟨result, first, loop⟩ := bind_ok.mp loop
    cases yields item result first
    exact fun found member => (List.mem_cons.mp member).elim (· ▸ first) (ih loop found)

/-- What source validation says about a circuit's names and expressions. -/
theorem circuit_checks {caps : Capabilities} {circuit : Circuit}
    (valid : circuit.validate caps = .ok ()) :
    (circuit.inputs.map (·.name)).Nodup ∧
      validateConstraints caps (types circuit.inputs) circuit.span circuit.constraints = .ok () ∧
      ∀ output ∈ circuit.outputs, output.value.validate caps (types circuit.inputs) = .ok () := by
  unfold Circuit.validate at valid
  simp only [seq_ok, ite_ok, throw_ok, false_and, and_false, false_or] at valid
  obtain ⟨names, _, _, _, _, conditions, returned, _⟩ := valid
  refine ⟨unique_nodup (by simpa using names), conditions, fun output member => ?_⟩
  have step := loop_ok ?yields returned output member
  case yields =>
    intro output result run
    repeat' split at run
    all_goals
      simp_all [pure, Except.pure, throw, throwThe, MonadExceptOf.throw, bind, Except.bind]
  cases checked : output.value.validate caps (types circuit.inputs) with
  | ok => rfl
  | error message =>
    unfold types at checked
    simp only [checked] at step
    repeat' split at step
    all_goals
      simp_all [pure, Except.pure, throw, throwThe, MonadExceptOf.throw, bind, Except.bind]

/-- The state in which an accepted circuit has read its inputs. -/
theorem circuit_inputs {inputs : List Input} (distinct : (inputs.map (·.name)).Nodup) :
    Here layout (types inputs) ((lowerCircuitInputs inputs).run {}).2 := by
  obtain ⟨traced, lowered⟩ := lowered_inputs (layout := layout) (step := lowerCircuitInput)
    (rest := inputs) (done := []) (fun input => keeps_circuitInput input)
    (fun input _ traced => circuitInput_entered input traced) (Traced.empty layout)
    ⟨by simp, by simp, by simp⟩ (by simpa using distinct)
  exact ⟨traced, lowered.scoped⟩

/-- Every condition and every returned field of an accepted circuit is lowered
at a site of its own lowering. -/
theorem circuit_sites (fab : FabLayouts layout) {caps : Capabilities} (jubjub : caps.jubjub = true)
    (foreign_ : caps.foreignValues = true) {circuit : Circuit}
    (valid : circuit.validate caps = .ok ()) :
    let final := ((lowerBody circuit).run {}).2
    (∀ condition ∈ circuit.constraints, ∃ state,
      Site layout (types circuit.inputs) final condition state) ∧
      ∀ output ∈ circuit.outputs, ∀ field ∈ output.value.nativeCallFields, ∃ state,
        Site layout (types circuit.inputs) final field state := by
  intro final
  obtain ⟨distinct, conditions, returned⟩ := circuit_checks valid
  have start := circuit_inputs (layout := layout) distinct
  obtain ⟨middle, _⟩ := constraint_sites fab start conditions (Grows.refl _)
  obtain ⟨fields, _⟩ := return_sites fab jubjub foreign_ (outputs := circuit.outputs) (values := [])
    middle returned (Grows.refl _)
  have ending : Grows ((lowerReturnFields circuit.outputs).run ((lowerConstraints
      circuit.constraints).run ((lowerCircuitInputs circuit.inputs).run {}).2).2).2 final := by
    show Grows _ ((do
      if !(_ : List String).isEmpty then bindPublic _
      emit "output" [("vals", toJson _)] : StateM LowerState Unit).run _).2
    split
    · exact (grows_push _ (Nat.le_refl _) fun _ member => member).trans
        (grows_push _ (Nat.le_refl _) fun _ member => member)
    · exact grows_push _ (Nat.le_refl _) fun _ member => member
  exact ⟨(constraint_sites fab start conditions (fields.trans ending)).2,
    (return_sites fab jubjub foreign_ middle returned ending).2⟩

/-- Every source condition of an accepted ledger call is lowered at a site of
its own lowering. -/
theorem entrypoint_sites (fab : FabLayouts layout) {caps : Capabilities} {entry : Entrypoint}
    (valid : entry.circuit.validate caps = .ok ()) (plan : Impact.Plan) :
    let final := ((lowerEntrypointBody entry plan).run {}).2
    ∀ condition ∈ entry.circuit.constraints, ∃ state,
      Site layout (types entry.circuit.inputs) final condition state := by
  intro final
  obtain ⟨distinct, conditions, _⟩ := circuit_checks valid
  obtain ⟨traced, lowered⟩ := lowered_inputs (layout := layout)
    (step := fun input => lowerByteInput input (entry.callInputs.contains input.name))
    (rest := entry.circuit.inputs) (done := []) (fun input => keeps_byteInput input _)
    (fun input _ traced => byteInput_entered input _ traced) (Traced.empty layout)
    ⟨by simp, by simp, by simp⟩ (by simpa using distinct)
  have start : Here layout (types entry.circuit.inputs)
      ((lowerEntrypointInputs entry).run {}).2 := ⟨traced, lowered.scoped⟩
  obtain ⟨middle, _⟩ := constraint_sites fab start conditions (Grows.refl _)
  let rest : StateM LowerState Unit := do
    lowerEntrypointAliases entry
    lowerLedgerReads entry plan
    lowerConstraints plan.guards
    lowerLedgerOperations plan
    let returned ← lowerReturnFields entry.returns
    emit "output" [("vals", toJson returned)]
  have keeps : Keeps True layout [] rest := by
    unfold rest lowerLedgerReads
    exact Keeps.bind (keeps_entrypointAliases fab _) fun _ =>
      Keeps.bind (Keeps.forIn fun read _ _ =>
        Keeps.bind (keeps_ledgerRead fab read) fun _ => by keep) fun _ =>
      Keeps.bind (keeps_constraints fab _) fun _ =>
      Keeps.bind (keeps_ledgerOperations fab _) fun _ =>
      Keeps.bind (keeps_returnFields fab _) fun _ => by keep
  exact (constraint_sites fab start conditions
    (keeps.at _ middle.traced (.inr trivial) (by simp)).2.1).2

end Program

section Reuse

variable {evaluate : Evaluator} {limit : Nat} {final : LowerState} {env : TypeEnv}
  {caps : Capabilities}

/-- Leaves the compiler holds at a point of a clean lowering read bytes. -/
theorem leaf_operand (checks : CheckRules evaluate) {value : ByteOperands} {state : LowerState}
    (traced : Traced layout state) (clean : ¬ Rejected state)
    (below : ∀ text ∈ value.values, Below state.next text) (leaves : Leaves state value)
    (open_ : value.packed = false) :
    Operand evaluate layout (Bytes false value.values.length) value.values state where
  traced := traced
  clean := clean
  below := below
  reads := fun _ accepted => by
    obtain ⟨xs, length, small, read⟩ := reads_leaves checks accepted fun text member =>
      (leaves open_ text member).resolve_left clean
    exact ⟨_, ⟨xs, length, small, rfl⟩, read⟩

/-- What the packing and leaf theorems need from an evaluator. `nativeRows` in
`ReuseEvaluator` meets all of it. -/
structure Rules (evaluate : Evaluator) (limit : Nat) : Prop where
  range : RangeRule evaluate
  bytes : ByteRows evaluate limit
  checks : CheckRules evaluate
  room : maxBytesLength ≤ limit

/-- Those rules, with the end of a lowering that an accepted build shipped. -/
structure Shipped (evaluate : Evaluator) (limit : Nat) (layout : String → Json)
    (final : LowerState) : Prop extends Rules evaluate limit where
  layouts : FabLayouts layout
  traced : Traced layout final
  clean : ¬ Rejected final

private theorem counted_leaves {value : ByteOperands} {length : Nat}
    (open_ : value.packed = false) (width : value.values.length = length) :
    Counted value length := by simpa [Counted, open_] using width

/-- Leaves lowered from a source byte string, ready for one step on them. -/
private theorem leaves_ready (shipped : Shipped evaluate limit layout final) {length : Nat}
    {value : Expr (.bytes length)} {state : LowerState} (here : Here layout env state)
    (valid : value.validate caps env = .ok ())
    (grows : Grows ((lowerBytes value).run state).2 final)
    (open_ : ((lowerBytes value).run state).1.packed = false) :
    Operand evaluate layout (Bytes false ((lowerBytes value).run state).1.values.length)
      ((lowerBytes value).run state).1.values ((lowerBytes value).run state).2 := by
  obtain ⟨after, _, below⟩ :=
    here.step (keeps_lowerBytes shipped.layouts value) (still_lowerBytes value)
  exact leaf_operand shipped.checks after.traced
    (fun rejected => shipped.clean (rejected.grows grows)) below
    (narrow_bytes shipped.layouts value valid here).1 open_

/-- A byte of leaves is a leaf. The shipped program behaves as if a native `nth`
had read it. -/
theorem byteAt_shipped (shipped : Shipped evaluate limit layout final) {length index : Nat}
    {value : Expr (.bytes length)} {state : LowerState} (here : Here layout env state)
    (valid : (Expr.bytesAt value index).validate caps env = .ok ()) :
    let ready := (lowerBytes value).run state
    let read := lowerFixedByteAt length index ready.1
    Grows (read.run ready.2).2 final → ready.1.packed = false →
      Interchange evaluate (rewrittenRows final.instructions) ready.2 final read
        (nativeByteAt length index ready.1) := by
  intro ready read grows open_
  checked valid
  obtain ⟨inner, bound, inside, _⟩ := valid
  obtain ⟨after, _, below⟩ :=
    here.step (keeps_lowerBytes shipped.layouts value) (still_lowerBytes value)
  have onward := ((keeps_fixedByteAt (clean := True) length index ready.1).at ready.2
    after.traced (.inr trivial) below).2.1
  have width : ready.1.values.length = length := by
    apply Classical.byContradiction
    intro wrong
    refine shipped.clean (Rejected.grows ?_ grows)
    have uneven : (ready.1.values.length != length) = true := by simpa using wrong
    simp only [read, lowerFixedByteAt, ge_iff_le, Nat.not_le.mpr inside, ite_false, open_,
      Bool.not_false, ite_true, uneven]
    exact (rejects "byte leaf count mismatch" ready.2)
  have operand := leaves_ready shipped here inner (onward.trans grows) open_
  rw [width] at operand
  have same := byteAt_equivalent (layout := layout) shipped.bytes (counted_leaves open_ width)
    inside (Nat.le_trans bound shipped.room)
  rw [open_] at same
  exact interchange shipped.range operand (Bytes.some _ _) same grows shipped.traced

private theorem uneven_rejects {state : LowerState} {left right : Nat} (wrong : left ≠ right) :
    (left != right) = true ∧ Rejected ((rejectLowering "byte leaf count mismatch").run state).2 :=
  ⟨by simpa using wrong, rejects _ _⟩

/-- A slice of leaves is a run of those leaves. The shipped program behaves as
if a native `slice` had produced it and every byte had been read back. -/
theorem slice_shipped (shipped : Shipped evaluate limit layout final) {length start stop : Nat}
    {value : Expr (.bytes length)} {state : LowerState} (here : Here layout env state)
    (valid : (Expr.sliceBytes value start stop).validate caps env = .ok ())
    (some_ : start < stop) :
    let ready := (lowerBytes value).run state
    let sliced := lowerFixedSlice length start stop ready.1
    Grows (sliced.run ready.2).2 final → ready.1.packed = false →
      Interchange evaluate (rewrittenRows final.instructions) ready.2 final sliced
        (everyByte (stop - start) (nativeSlice length start stop ready.1)) := by
  intro ready sliced grows open_
  checked valid
  obtain ⟨_, bound, inside, inner⟩ := valid
  obtain ⟨ordered, inside⟩ : start ≤ stop ∧ stop ≤ length := by simpa using inside
  obtain ⟨after, _, below⟩ :=
    here.step (keeps_lowerBytes shipped.layouts value) (still_lowerBytes value)
  have onward := ((keeps_fixedSlice (clean := True) length start stop ready.1).at ready.2
    after.traced (.inr trivial) below).2.1
  have width : ready.1.values.length = length := by
    apply Classical.byContradiction
    intro wrong
    refine shipped.clean (Rejected.grows ?_ grows)
    obtain ⟨uneven, rejected⟩ := uneven_rejects (state := ready.2) wrong
    have different : (start == stop) = false := by simp; omega
    simp only [sliced, lowerFixedSlice, ordered, inside, decide_true, Bool.and_self,
      Bool.not_true, Bool.false_eq_true, ite_false, different, open_, Bool.not_false, ite_true,
      uneven]
    exact rejected
  have operand := leaves_ready shipped here inner (onward.trans grows) open_
  rw [width] at operand
  exact interchange shipped.range operand (Bytes.some _ _)
    (slice_equivalent shipped.bytes open_ (counted_leaves open_ width) some_ inside
      (Nat.le_trans (Nat.le_trans bound (by decide)) shipped.room)) grows shipped.traced

/-- Joined leaves are listed in order. The shipped program behaves as if a
native `concat` had joined them and every byte had been read back. -/
theorem concat_shipped (shipped : Shipped evaluate limit layout final) {first second : Nat}
    {left : Expr (.bytes first)} {right : Expr (.bytes second)} {state : LowerState}
    (here : Here layout env state)
    (valid : (Expr.concatBytes left right).validate caps env = .ok ())
    (some_ : 0 < first) (more : 0 < second) :
    let one := (lowerBytes left).run state
    let two := (lowerBytes right).run one.2
    let joined := lowerFixedConcat first second one.1 two.1
    Grows (joined.run two.2).2 final → one.1.packed = false → two.1.packed = false →
      Interchange evaluate (rewrittenRows final.instructions) two.2 final joined
        (everyByte (first + second) (nativeConcat first second one.1 two.1)) := by
  intro one two joined grows open_ other
  checked valid
  obtain ⟨_, bound, innerLeft, innerRight⟩ := valid
  obtain ⟨middle, _, belowLeft⟩ :=
    here.step (keeps_lowerBytes shipped.layouts left) (still_lowerBytes left)
  obtain ⟨after, later, belowRight⟩ :=
    middle.step (keeps_lowerBytes shipped.layouts right) (still_lowerBytes right)
  have below : ∀ text ∈ one.1.values ++ two.1.values, Below two.2.next text := fun text member =>
    (List.mem_append.mp member).elim (fun held => (belowLeft text held).mono later.next)
      (belowRight text)
  have onward := ((keeps_fixedConcat (clean := True) first second one.1 two.1).at two.2
    after.traced (.inr trivial) below).2.1
  have widths : one.1.values.length = first ∧ two.1.values.length = second := by
    apply Classical.byContradiction
    intro wrong
    refine shipped.clean (Rejected.grows ?_ grows)
    have uneven : (one.1.values.length != first || two.1.values.length != second) = true := by
      simpa only [Bool.or_eq_true, bne_iff_ne, ne_eq, Classical.not_and_iff_not_or_not] using wrong
    have positive : (first == 0) = false ∧ (second == 0) = false := by
      constructor <;> simp <;> omega
    simp only [joined, lowerFixedConcat, positive.1, positive.2, open_, other, Bool.not_false,
      Bool.and_self, ite_true, uneven, Bool.false_eq_true, ite_false]
    exact rejects "byte leaf count mismatch" two.2
  have clean : ¬ Rejected two.2 := fun rejected =>
    shipped.clean (rejected.grows (onward.trans grows))
  have leavesLeft := (narrow_bytes shipped.layouts left innerLeft here).1.grows later
  have leavesRight := (narrow_bytes shipped.layouts right innerRight middle).1
  have operand : Operand evaluate layout (Both (Bytes false first) (Bytes false second))
      (one.1.values ++ two.1.values) two.2 := by
    refine ⟨after.traced, clean, below, fun assignment accepted => ?_⟩
    obtain ⟨xs, wide, small, read⟩ := reads_leaves shipped.checks accepted fun text member =>
      (leavesLeft open_ text member).resolve_left clean
    obtain ⟨ys, long, low, seen⟩ := reads_leaves shipped.checks accepted fun text member =>
      (leavesRight other text member).resolve_left clean
    exact ⟨_, ⟨_, _, ⟨xs, wide.trans widths.1, small, rfl⟩, ⟨ys, long.trans widths.2, low, rfl⟩,
      rfl⟩, reads_append.mpr ⟨_, _, rfl, read, seen⟩⟩
  have kind : ∃ values, Both (Bytes false first) (Bytes false second) values :=
    (Bytes.some false first).elim fun xs left => (Bytes.some false second).elim fun ys right =>
      ⟨_, xs, ys, left, right, rfl⟩
  exact interchange shipped.range operand kind (concat_equivalent shipped.bytes open_ other
    (counted_leaves open_ widths.1) (counted_leaves other widths.2) some_ more
    (Nat.le_trans (Nat.le_trans bound (by decide)) shipped.room)) grows shipped.traced

/-- A byte of a reversed Bytes32 is read as the mirrored leaf. The shipped
program behaves as if the string had been reversed first. -/
theorem reversedByte_shipped (shipped : Shipped evaluate limit layout final) {index : Nat}
    {value : Expr (.bytes 32)} {state : LowerState} (here : Here layout env state)
    (valid : (Expr.bytesAt (.reverseBytes32 value) index).validate caps env = .ok ()) :
    let ready := (lowerBytes value).run state
    let read := lowerReversedBytes32ByteAt index ready.1
    Grows (read.run ready.2).2 final → ready.1.packed = false →
      Interchange evaluate (rewrittenRows final.instructions) ready.2 final read
        (lowerFixedReverse 32 ready.1 >>= lowerFixedByteAt 32 index) := by
  intro ready read grows open_
  checked valid
  obtain ⟨⟨_, inner⟩, _, inside, _⟩ := valid
  obtain ⟨after, _, below⟩ :=
    here.step (keeps_lowerBytes shipped.layouts value) (still_lowerBytes value)
  have onward := ((keeps_reversedByteAt (clean := True) index ready.1).at ready.2
    after.traced (.inr trivial) below).2.1
  have width : ready.1.values.length = 32 := by
    apply Classical.byContradiction
    intro wrong
    refine shipped.clean (Rejected.grows ?_ grows)
    have uneven : (ready.1.values.length != 32) = true := by simpa using wrong
    have mirrored : 31 - index < 32 := by omega
    simp only [read, lowerReversedBytes32ByteAt, lowerFixedByteAt, ge_iff_le,
      Nat.not_le.mpr inside, Nat.not_le.mpr mirrored, ite_false, open_, Bool.not_false, ite_true,
      uneven]
    exact rejects "byte leaf count mismatch" ready.2
  have operand := leaves_ready shipped here inner (onward.trans grows) open_
  rw [width] at operand
  have same := reversedByte_equivalent (layout := layout) shipped.bytes (counted_leaves open_ width)
    inside (Nat.le_trans (by decide) shipped.room)
  rw [open_] at same
  exact interchange shipped.range operand (Bytes.some _ _) same grows shipped.traced

/-- A byte widened to Bytes32 is one leaf and 31 zeros. The shipped program
behaves as if a native `to_bytes` had encoded it and every byte had been read
back. -/
theorem widened_shipped (shipped : Shipped evaluate limit layout final) {maximum : Nat}
    {value : Expr (.uint maximum)} {state : LowerState} (here : Here layout env state)
    (narrow : maximum ≤ 255) (valid : value.validate caps env = .ok ()) :
    let ready := (lowerExpr value).run state
    Grows ready.2 final →
      Interchange evaluate (rewrittenRows final.instructions) ready.2 final
        (pure (widenedLeaves ready.1) : StateM LowerState ByteOperands)
        (everyByte 32 (nativeToBytes32 ready.1)) := by
  intro ready grows
  obtain ⟨after, _, below⟩ :=
    here.step (keeps_lowerExpr shipped.layouts value) (still_lowerExpr value)
  have operand : Operand evaluate layout (Bytes false 1) [ready.1] ready.2 :=
    leaf_operand (value := {values := [ready.1]}) shipped.checks after.traced
      (fun rejected => shipped.clean (rejected.grows grows)) below
      (fun _ text member => List.mem_singleton.mp member ▸
        narrow_unsigned shipped.layouts value narrow valid here) rfl
  exact interchange shipped.range operand (Bytes.some _ _)
    (widened_equivalent shipped.bytes _ (Nat.le_trans (by decide) shipped.room)) grows
    shipped.traced

/-- Packing up to 31 leaves skips literal zeros and scales once over a run of
them. The shipped program behaves as if every byte had been packed. The leaves
may have been lowered earlier than they are packed. -/
theorem packing_shipped (shipped : Shipped evaluate limit layout final) {length : Nat}
    {value : Expr (.bytes length)} {state later : LowerState} (here : Here layout env state)
    (valid : value.validate caps env = .ok ()) (traced : Traced layout later)
    (since : Grows ((lowerBytes value).run state).2 later) {bytes : List String}
    (part : ∀ text ∈ bytes, text ∈ ((lowerBytes value).run state).1.values)
    (fits : bytes.length ≤ 31) (open_ : ((lowerBytes value).run state).1.packed = false)
    (grows : Grows ((packBytes bytes).run later).2 final) :
    Interchange evaluate (rewrittenRows final.instructions) later final (packBytes bytes)
      (packEvery bytes) := by
  obtain ⟨_, _, below⟩ :=
    here.step (keeps_lowerBytes shipped.layouts value) (still_lowerBytes value)
  have known : ∀ text ∈ bytes, Below later.next text := fun text member =>
    (below text (part text member)).mono since.next
  have onward := ((keeps_packBytes (clean := True) bytes).at later traced (.inr trivial)
    known).2.1
  have operand := leaf_operand (value := {values := bytes}) shipped.checks traced
    (fun rejected => shipped.clean (rejected.grows (onward.trans grows))) known
    (fun _ text member =>
      ((narrow_bytes shipped.layouts value valid here).1 open_ text (part text member)).grows since)
    rfl
  exact interchange shipped.range operand (Bytes.some _ _)
    (packing_equivalent shipped.bytes.toArithmetic bytes fits) grows shipped.traced

/-- `byteAt_shipped` at a site of the program, so with no premise about how the
lowering goes on. -/
theorem byteAt_site (shipped : Shipped evaluate limit layout final) {length index : Nat}
    {value : Expr (.bytes length)} {state : LowerState}
    (site : Site layout env final (.bytesAt value index) state)
    (plain : lookedThrough value = false) :
    let ready := (lowerBytes value).run state
    ready.1.packed = false →
      Interchange evaluate (rewrittenRows final.instructions) ready.2 final
        (lowerFixedByteAt length index ready.1) (nativeByteAt length index ready.1) := by
  intro ready open_
  obtain ⟨_, valid⟩ := site.valid
  have grows := site.grows
  rw [lowerExpr_bytesAt value index plain] at grows
  exact byteAt_shipped shipped site.here valid grows open_

/-- The leaves behind one 31-byte field of a byte string. Fields are numbered
from the last chunk. -/
def fieldLeaves (length index : Nat) (leaves : List String) : List String :=
  (leaves.drop ((Noctium.bytesChunkCount length - 1 - index) * 31)).take 31

/-- `packing_shipped` where a program packs one 31-byte field, as every returned
or disclosed byte string does. The chunk is a run of up to 31 leaves. -/
theorem field_site (shipped : Shipped evaluate limit layout final) {length index : Nat}
    {value : Expr (.bytes length)} {state : LowerState}
    (site : Site layout env final (.bytesField value index) state) :
    let ready := (lowerBytes value).run state
    ready.1.packed = false →
      Interchange evaluate (rewrittenRows final.instructions) ready.2 final
        (packBytes (fieldLeaves length index ready.1.values))
        (packEvery (fieldLeaves length index ready.1.values)) := by
  intro ready open_
  obtain ⟨_, valid⟩ := site.valid
  have grows := site.grows
  let field : StateM LowerState String := do
    if index ≥ Noctium.bytesChunkCount length then
      rejectLowering "byte field chunk index is out of range"
      return "0x00"
    if ready.1.values.length != length then
      rejectLowering "byte leaf count mismatch"
      return "0x00"
    packBytes (fieldLeaves length index ready.1.values)
  have shape : ((lowerExpr (.bytesField value index)).run state) = field.run ready.2 := by
    simp only [lowerExpr]
    show StateT.run (if _ then _ else if ready.1.packed = true then _ else _) ready.2 = _
    simp only [open_, Bool.false_eq_true, ite_false]
    rfl
  rw [shape] at grows
  checked valid
  have packs : field.run ready.2 =
      (packBytes (fieldLeaves length index ready.1.values)).run ready.2 := by
    unfold field at grows ⊢
    split at grows
    · exact absurd (Rejected.grows (rejects _ _) grows) shipped.clean
    · next inside =>
      rw [ite_eq_right inside]
      split at grows
      · exact absurd (Rejected.grows (rejects _ _) grows) shipped.clean
      · next even => rw [ite_eq_right even]
  rw [packs] at grows
  exact packing_shipped shipped site.here valid.1
    (site.here.step (keeps_lowerBytes shipped.layouts value) (still_lowerBytes value)).1.traced
    (Grows.refl _) (fun _ member => List.mem_of_mem_drop (List.mem_of_mem_take member))
    (List.length_take_le _ _) open_ grows

/-- An accepted ordinary build of a circuit meets every premise about the end of
its lowering, and lowers each condition and returned field at a site. -/
theorem circuit_ready (rules : Rules evaluate limit) {circuit : Circuit} {program : Json}
    (accepted : lowerCircuit circuit ShippedRewrites.defaultRewrites = .ok program) :
    let pruned := Passes.pruneCircuit circuit
    let final := ((lowerBody pruned).run {}).2
    Native.arrayField program "instructions" = .ok (rewrittenRows final.instructions) ∧
      Shipped evaluate limit fabLayout final ∧
      (∀ condition ∈ pruned.constraints, ∃ state,
        Site fabLayout (types pruned.inputs) final condition state) ∧
      ∀ output ∈ pruned.outputs, ∀ field ∈ output.value.nativeCallFields, ∃ state,
        Site fabLayout (types pruned.inputs) final field state := by
  intro pruned final
  obtain ⟨rows, traced, clean⟩ := circuit_shipped accepted
  refine ⟨rows, ⟨rules, fabLayouts, traced, clean⟩, ?_⟩
  simp only [lowerCircuit, bind_ok] at accepted
  obtain ⟨_, _, _, valid, _⟩ := accepted
  exact circuit_sites fabLayouts rfl rfl valid

/-- The same for an accepted ordinary build of a ledger call. -/
theorem entrypoint_ready (rules : Rules evaluate limit) {state : List StateDecl}
    {entry : Entrypoint} {program : Json}
    (accepted : lowerEntrypoint state entry ShippedRewrites.defaultRewrites = .ok program) :
    let pruned := Passes.pruneEntrypoint entry
    ∃ plan, Impact.lowerLedger state pruned = .ok plan ∧
      let final := ((lowerEntrypointBody pruned plan).run {}).2
      Native.arrayField program "instructions" = .ok (rewrittenRows final.instructions) ∧
        Shipped evaluate limit fabLayout final ∧
        ∀ condition ∈ pruned.circuit.constraints, ∃ state,
          Site fabLayout (types pruned.circuit.inputs) final condition state := by
  intro pruned
  obtain ⟨plan, planned, rows, traced, clean⟩ := entrypoint_shipped accepted
  exact ⟨plan, planned, rows, ⟨rules, fabLayouts, traced, clean⟩,
    entrypoint_sites fabLayouts
    (GenericStateEffectValidation.lowerLedger_circuit_validated_source state pruned plan planned)
    plan⟩

end Reuse

end Noctium.Verification.ReuseSites
