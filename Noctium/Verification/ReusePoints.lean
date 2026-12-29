import Noctium.Verification.ReuseBytes

/-! Point decoding, checked coordinate reconstruction and the input bridge keep
the cache trace. -/
namespace Noctium.Verification.ReuseHelpers

open Lean Noctium.Backend Zkir ScalarLowering ReuseSemantics ReuseCache ReuseKeys ReuseTrace
  ReuseTactic
open Noctium.Zkir (WrittenRow)

open Noctium.Backend.Zkir.Internal (rejectLowering lowerPointCoordinates lowerPointFromCoordinatesFresh
  lowerPointFromCoordinatesFinish lowerPointFromCoordinates lowerForeignConstant
  assertEqual byteChunks lowerFixedBytesFromChunks lowerForeignToBytes lowerForeignFromBytes
  lowerFromBytes32 lowerFromBytes lowerInputRead lowerInputRequirement lowerInputRequirements
  lowerInputReads insertAlias insertByteAlias lowerJubjubScalarFromNative
  lowerJubjubScalarToNative)

variable {layout : String → Json} {inputs : List String} {clean : Prop}

attribute [keep_rule] keeps_fromBytes32 keeps_fromBytes

@[keep_rule] theorem keeps_foreignFromBytes (kind : Foreign.Kind) (length : Nat)
    (value : ByteOperands) :
    Keeps clean layout value.values (lowerForeignFromBytes kind length value) := by
  by_cases empty : length = 0
  · subst empty
    have zero : ((0 : Nat) == 0) = true := rfl
    cases kind with
    | base | scalar => simp only [lowerForeignFromBytes, zero, ite_true]; keep
    | point curve =>
      simp only [lowerForeignFromBytes, zero, ite_true]
      split
      · keep
      · exact Keeps.bind (keeps_reject _) fun _ => by keep
  · rw [foreignFromBytes_shape kind length value empty]
    cases kind with
    | base | scalar =>
      refine Keeps.bind (by keep) fun chunks => Keeps.bind (by keep) fun bytes =>
        Keeps.bind ((keeps_foreignFromBytesRow _ length bytes).weaken (by held_names)) fun _ =>
          Keeps.pure (by held_names)
    | point curve =>
      have tail : ∀ {fact names}, (∀ text ∈ value.values, text ∈ names) →
          Keeps fact layout names (do
            let chunks ← byteChunks length value
            let bytes ← lowerFixedBytesFromChunks length chunks
            let output ← cachedRow ("foreign_from_bytes:" ++ (Foreign.Kind.point curve).nativeName,
              [bytes], some length) fun out => .fromBytes bytes ((Foreign.Kind.point curve).nativeName) out
            let roundtrip ← lowerForeignToBytes (.point curve) output
            for (original, encoded) in chunks.zip roundtrip.values do assertEqual original encoded
            pure output) := by
        intro fact names held
        refine Keeps.bind (by keep) fun chunks => Keeps.bind (by keep) fun bytes =>
          Keeps.bind ((keeps_foreignFromBytesRow _ length bytes).weaken (by held_names))
            fun output =>
            Keeps.bind (by keep) fun roundtrip => ?_
        refine Keeps.bind ((keeps_roundtrip chunks roundtrip.values).weaken ?_) fun _ => ?_
        · held_names
        · keep
      simp only
      split
      · exact tail fun _ member => member
      · exact Keeps.bind (keeps_reject _) fun _ => tail (by held_names)

/-- A cache entry may be added once its row is in the output. -/
theorem Traced.remember {state : LowerState} (traced : Traced layout state)
    {key : Zkir.ExpressionKey} {out : String} (justified : Justified layout state key out)
    (known : Allocated state.next out) :
    Traced layout {state with expressions := (key, out) :: state.expressions} := by
  have grows : Grows state {state with expressions := (key, out) :: state.expressions} :=
    ⟨Nat.le_refl _, ⟨[], (List.append_nil _).symm⟩, fun _ member => List.mem_cons_of_mem _ member⟩
  exact {
    built := traced.built
    rows := traced.rows
    cache := traced.cache.imp (·.grows grows) fun cached found output member => by
      rcases List.mem_cons.mp member with same | old
      · cases same; exact justified.grows grows
      · exact (cached found output old).grows grows
    results := fun found output member => by
      rcases List.mem_cons.mp member with same | old
      · cases same; exact known
      · exact traced.results found output old
    coordinates := traced.coordinates
    coordinateNames := traced.coordinateNames
    aliases := traced.aliases
    byteAliases := traced.byteAliases }

/-- The checks that follow a reconstruction, before it enters the cache. -/
def pointChecks (x y point : String) : StateM LowerState Unit := do
  let (actualX, actualY) ← lowerPointCoordinates point
  emit (.equal x actualX)
  emit (.equal y actualY)

theorem keeps_pointChecks (x y point : String) :
    Keeps clean layout [x, y, point] (pointChecks x y point) := by
  unfold pointChecks
  keep

private theorem coordinates_recorded (point : String) (state : LowerState) :
    (point, ((lowerPointCoordinates point).run state).1) ∈
      ((lowerPointCoordinates point).run state).2.pointCoordinates := by
  cases hit : state.pointCoordinates.lookup point with
  | some outputs =>
    have run : (lowerPointCoordinates point).run state = (outputs, state) := by
      simp [lowerPointCoordinates, hit]
      rfl
    rw [run]
    exact ScalarValidationMeaning.lookup_member hit
  | none =>
    simp [lowerPointCoordinates, hit, fresh, emit, StateT.run_get]
    exact List.mem_cons_self

/-- The checks leave the coordinate row and both equalities in the output. -/
private theorem pointChecks_rows (x y point : String) {state : LowerState}
    (traced : Traced layout state) (below : Below state.next point) :
    ∃ actualX actualY, Named actualX ∧ Named actualY ∧
      ∀ raw ∈ [instruction "into_coordinates" [("point", toJson point),
          ("outputs", toJson [actualX, actualY])],
        instruction "constrain_eq" [("a", toJson x), ("b", toJson actualX)],
        instruction "constrain_eq" [("a", toJson y), ("b", toJson actualY)]],
        raw ∈ ((pointChecks x y point).run state).2.instructions.toList := by
  have opened := keeps_coordinates (clean := True) (layout := layout) point
  obtain ⟨after, _, _⟩ := opened.at state traced (.inr trivial) (by simpa using below)
  have entry := coordinates_recorded point state
  have row := after.coordinates _ _ _ entry
  have names := after.coordinateNames _ _ _ entry
  refine ⟨_, _, names.1.named, names.2.named, fun raw member => ?_⟩
  have rows : ((pointChecks x y point).run state).2.instructions =
      ((((lowerPointCoordinates point).run state).2.instructions.push (instruction "constrain_eq"
        [("a", toJson x), ("b", toJson ((lowerPointCoordinates point).run state).1.1)])).push
          (instruction "constrain_eq" [("a", toJson y),
            ("b", toJson ((lowerPointCoordinates point).run state).1.2)])) := by
    have pushed : ((pointChecks x y point).run state).2.rows =
        (((lowerPointCoordinates point).run state).2.rows.push
          (.row (.equal x ((lowerPointCoordinates point).run state).1.1))).push
            (.row (.equal y ((lowerPointCoordinates point).run state).1.2)) := rfl
    simp only [LowerState.instructions, pushed, Array.map_push]
    rfl
  rw [rows]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl
  · simp only [Array.toList_push, List.mem_append]
    exact .inl (.inl row)
  · simp
  · simp

@[keep_rule] theorem keeps_pointFromCoordinates (x y : String) :
    Keeps clean layout [x, y] (lowerPointFromCoordinates x y) := by
  have checks := fun point =>
    keeps_pointChecks (clean := clean) (layout := layout) x y point
  suffices moves : Advances clean layout [x, y] (lowerPointFromCoordinates x y) by
    unfold Keeps
    let miss : StateM LowerState String := do
      let point ← lowerPointFromCoordinatesFresh x y
      pointChecks x y point
      modify fun state => {state with
        expressions := (("from_coordinates_jubjub", [x, y], none), point) :: state.expressions}
      pure point
    refine ⟨moves, .cached (key := ("from_coordinates_jubjub", [x, y], none)) (found := id)
      (miss := miss)
      (by lookup_shape lowerPointFromCoordinates ("from_coordinates_jubjub", [x, y], none))
      ?_ moves⟩
    have first : Keeps clean layout [x, y] (lowerPointFromCoordinatesFresh x y) := by
      unfold lowerPointFromCoordinatesFresh
      keep
    have last : ∀ (point : String) state, Grows state ((do
        modify fun state => {state with
          expressions := (("from_coordinates_jubjub", [x, y], none), point) :: state.expressions}
        pure point : StateM LowerState String).run state).2 := fun point state =>
      ⟨Nat.le_refl _, ⟨[], (List.append_nil _).symm⟩, fun _ member => List.mem_cons_of_mem _ member⟩
    have second := fun point => (checks point).fewer (inputs := Texts.texts point ++ [x, y])
      (by simp [Texts.texts])
    refine .bind first (fun point => .bind (second point) (fun _ => .blind fun _ => rfl)
      fun _ state _ _ _ => last point state) ?_
    intro point state traced sound below
    exact (((second point).at state traced sound below).2.1).trans (last _ _)
  intro state traced sound below
  let key : Zkir.ExpressionKey := ("from_coordinates_jubjub", [x, y], none)
  cases hit : state.expressions.lookup key with
  | some output =>
    have run : (lowerPointFromCoordinates x y).run state = (output, state) := by
      have found : state.expressions.lookup ("from_coordinates_jubjub", [x, y], none) =
          some output := hit
      simp only [lowerPointFromCoordinates, StateT.run_bind, StateT.run_get, pure_bind, found]
      rfl
    rw [run]
    refine ⟨traced, Grows.refl _, fun text member => ?_⟩
    rw [List.mem_singleton.mp member]
    exact (traced.results _ output (ScalarValidationMeaning.lookup_member hit)).below
  | none =>
    let point := freshName state.next
    let raw := Emitted.row (.fromCoordinates (x, y) point)
    let middle : LowerState := {state with
      next := state.next + 1
      rows := state.rows.push raw}
    let final := ((pointChecks x y point).run middle).2
    have run : (lowerPointFromCoordinates x y).run state = (point, {final with
        expressions := (key, point) :: final.expressions}) := by
      have miss : state.expressions.lookup ("from_coordinates_jubjub", [x, y], none) = none := hit
      simp only [lowerPointFromCoordinates, StateT.run_bind, StateT.run_get, pure_bind, miss]
      rfl
    have names : ∀ name ∈ mentions raw.write, Below (state.next + 1) name := by
      intro name member
      have shown := mentions_instruction member
      simp only [Noctium.Zkir.Row.fields, fieldTexts, List.flatMap_cons, List.flatMap_nil,
        texts_string, texts_list] at shown
      simp at shown
      rcases shown with rfl | rfl | rfl
      · exact (below _ (by simp)).mono (Nat.le_succ _)
      · exact (below _ (by simp)).mono (Nat.le_succ _)
      · exact Below.fresh (Nat.lt_succ_self _)
    have middleTraced : Traced layout middle :=
      traced.extend raw (Nat.le_succ _) names [] (by simp)
    have middleGrows : Grows state middle := grows_push raw (Nat.le_succ _) fun _ member => member
    have pointNamed : Allocated middle.next point := Allocated.fresh (Nat.lt_succ_self _)
    obtain ⟨finalTraced, finalGrows, _⟩ := (checks point).at middle middleTraced
      (sound.imp (·.grows middleGrows) id) (by
        intro text member
        simp only [List.mem_cons, List.not_mem_nil, or_false] at member
        rcases member with rfl | rfl | rfl
        · exact (below _ (by simp)).mono middleGrows.next
        · exact (below _ (by simp)).mono middleGrows.next
        · exact pointNamed.below)
    have justified : Justified layout final key point := by
      obtain ⟨actualX, actualY, xNamed, yNamed, rows⟩ :=
        pointChecks_rows x y point middleTraced pointNamed.below
      refine .jubjubPoint xNamed yNamed (finalGrows.member ?_) (rows _ (by simp))
        (rows _ (by simp)) (rows _ (by simp))
      rw [jubjubPoint_row]
      exact pushed_row (before := state) (row := raw) rfl
    have remembered := Traced.remember finalTraced justified (pointNamed.mono finalGrows.next)
    rw [run]
    refine ⟨remembered, (middleGrows.trans finalGrows).trans
      ⟨Nat.le_refl _, ⟨[], (List.append_nil _).symm⟩, fun _ member => List.mem_cons_of_mem _ member⟩, ?_⟩
    intro text member
    rw [List.mem_singleton.mp member]
    exact (pointNamed.mono finalGrows.next).below

end Noctium.Verification.ReuseHelpers
