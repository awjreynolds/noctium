import Noctium.Verification.ReuseReroute
import Noctium.Verification.ReuseProgram

/-! A cache hit is exact. The rows a miss would have emitted for the same key
are copies of rows already present, so every hit in a compiled program can be
undone without changing what the program accepts or shows. No fact about a
hash, curve, byte or field operation is used. -/
namespace Noctium.Verification.ReuseExact

open Lean Noctium.Backend Zkir ScalarLowering ReuseSemantics ReuseCache ReuseKeys ReuseTrace
  ReuseReroute ReuseLowering ReuseProgram

/-- The rows a cache miss emits for `key`. `made` lists every new name and
`cached` the new names the cache hands to later uses. -/
inductive Emission (layout : String → Json) :
    Zkir.ExpressionKey → List Json → List Nat → List Nat → Prop
  | row {key : Zkir.ExpressionKey} {outs : List Nat} (simple : compound key = false) :
      Emission layout key [keyRow layout key (outs.map freshName)] outs outs
  | nativeToBool {value : String} {yes no out : Nat} :
      Emission layout ("native_to_bool", [value], none)
        [keyRow layout ("load_constant:Bool", ["0x01"], none) [freshName yes],
          keyRow layout ("load_constant:Bool", ["0x00"], none) [freshName no],
          keyRow layout ("cond_select", [value, freshName yes, freshName no], none) [freshName out]]
        [yes, no, out] [out]
  | boolGate {opcode left right : String} {result out : Nat}
      (known : opcode ∈ ["and", "or", "xor"]) :
      Emission layout ("typed_bool:" ++ opcode, [left, right], none)
        [instruction opcode [("inputs", toJson [left, right]),
            ("output", toJson (freshName result))],
          keyRow layout ("encode_byte", [freshName result], none) [freshName out]]
        [result, out] [out]
  | jubjubPoint {x y : String} {out actualX actualY : Nat} :
      Emission layout ("from_coordinates_jubjub", [x, y], none)
        [keyRow layout ("from_coordinates_jubjub", [x, y], none) [freshName out],
          instruction "into_coordinates" [("point", toJson (freshName out)),
            ("outputs", toJson [freshName actualX, freshName actualY])],
          instruction "constrain_eq" [("a", toJson x), ("b", toJson (freshName actualX))],
          instruction "constrain_eq" [("a", toJson y), ("b", toJson (freshName actualY))]]
        [out, actualX, actualY] [out]

private theorem indexes : ∀ {texts : List String}, (∀ text ∈ texts, Named text) →
    ∃ found : List Nat, texts = found.map freshName
  | [], _ => ⟨[], rfl⟩
  | text :: rest, named => by
    obtain ⟨index, same⟩ := named text (by simp)
    obtain ⟨others, equal⟩ := indexes fun other member =>
        named other (List.mem_cons_of_mem _ member)
    exact ⟨index :: others, by rw [same, equal]; rfl⟩

/-- One copied row, with later rows moved to its names. -/
private theorem copy_unshares {before after later : List Json} {body : Body} {olds news : List Nat}
    (plain : body.Plain) (single : body.plural = false → olds.length = 1)
    (length : olds.length = news.length) (nodup : news.Nodup)
    (copied : body.row (olds.map freshName) ∈ before)
    (unused : ∀ raw ∈ before ++ after, ∀ new ∈ news, freshName new ∉ mentions raw)
    (moved : Each (Rerouted (olds.zip news)) after later) :
    Unshares (before ++ after) (before ++ body.row (news.map freshName) :: later) :=
  .step ⟨⟨before, after, later, body, olds, news, rfl, rfl, plain, single, length, nodup, copied,
    unused, moved⟩⟩ (.refl _)

/-- Copy the row of one key. -/
private theorem key_unshares {layout : String → Json} {before : List Json}
    {key : Zkir.ExpressionKey} {outs : List Nat} {old : Nat}
    (real : keyRow layout key (outs.map freshName) ≠ Json.null)
    (slot : outs[position key]? = some old)
    (copied : keyRow layout key (outs.map freshName) ∈ before) :
    ∃ olds : List Nat, olds[position key]? = some old ∧
      ∀ {after later : List Json} {news : List Nat}, news.length = olds.length → news.Nodup →
      (∀ raw ∈ before ++ after, ∀ new ∈ news, freshName new ∉ mentions raw) →
      Each (Rerouted (olds.zip news)) after later →
      Unshares (before ++ after) (before ++ keyRow layout key (news.map freshName) :: later) := by
  cases found : keyBody layout key with
  | none => exact absurd (by simp [keyRow, found]) real
  | some body =>
    obtain ⟨plain, first⟩ := keyBody_plain layout key body found
    simp only [keyRow, found] at copied ⊢
    cases plural : body.plural with
    | true =>
      exact ⟨outs, slot, fun length nodup unused moved =>
        copy_unshares plain (by simp [plural]) length.symm nodup copied unused moved⟩
    | false =>
      rw [first plural] at slot ⊢
      refine ⟨[old], rfl, fun length nodup unused moved =>
        copy_unshares plain (fun _ => rfl) length.symm nodup ?_ unused moved⟩
      cases outs with
      | nil => simp at slot
      | cons head rest =>
        have here : head = old := by simpa using slot
        subst here
        have same : body.row ((head :: rest).map freshName) = body.row ([head].map freshName) := by
          simp [Body.row, plural]
        exact same ▸ copied

/-- Point rows already copied at the other of two rows with one key. -/
private theorem key_switches {layout : String → Json} {before after later : List Json}
    {key : Zkir.ExpressionKey} {old new : Nat} {body : Body}
    (found : keyBody layout key = some body)
    (first : keyRow layout key [freshName old] ∈ before)
    (second : keyRow layout key [freshName new] ∈ before)
    (moved : Each (Rerouted [(old, new)]) after later) :
    Unshares (before ++ after) (before ++ later) := by
  have plain := (keyBody_plain layout key body found).1
  simp only [keyRow, found] at first second
  exact .switch ⟨⟨before, after, later, body, [old], [new], rfl, rfl, plain, fun _ => rfl, rfl,
    first, second, moved⟩⟩ (.refl _)

/-- Copy a row with one output. -/
private theorem key_copies {layout : String → Json} {before after later : List Json}
    {key : Zkir.ExpressionKey} {old new : Nat} {body : Body}
    (found : keyBody layout key = some body)
    (copied : keyRow layout key [freshName old] ∈ before)
    (unused : ∀ raw ∈ before ++ after, freshName new ∉ mentions raw)
    (moved : Each (Rerouted [(old, new)]) after later) :
    Unshares (before ++ after) (before ++ keyRow layout key [freshName new] :: later) := by
  have plain := (keyBody_plain layout key body found).1
  simp only [keyRow, found] at copied ⊢
  exact copy_unshares (olds := [old]) (news := [new]) plain (fun _ => rfl) rfl (by simp) copied
    (by simpa using unused) moved

private theorem kept (pairs : List (Nat × Nat)) (rows : List Json) :
    Each (Rerouted pairs) rows rows := Each.refl (Rerouted.refl pairs) rows

private theorem boolConstant_body (layout : String → Json) (operand : String) :
    keyBody layout ("load_constant:Bool", [operand], none) = some ⟨"load_constant",
      [("type", toJson "Bool"), ("encoding", toJson [operand])], false⟩ := by
  have parts := tagged "Bool" "load_constant" (by decide)
  have spelled : "load_constant" ++ ":" ++ "Bool" = "load_constant:Bool" := by decide
  rw [spelled] at parts
  simp only [keyBody, parts.1, parts.2]

private theorem moved_operand {pairs : List (Nat × Nat)} {old new : Nat} (label : String)
    (operand : label ∈ operandLabels) (pair : (old, new) ∈ pairs) :
    FieldMoved (Agree pairs) (label, toJson (freshName old)) (label, toJson (freshName new)) :=
  .inr ⟨rfl, operand, [_], [_], texts_string _, texts_string _,
    .cons (Moved.pair (pair := (old, new)) pair) .nil⟩

private theorem fresh_apart {first second : Nat} (different : first ≠ second) :
    freshName first ≠ freshName second := fun equal =>
  different (ScalarInstructionEncoding.fresh_name_injective equal)

private theorem compound_native (value : String) :
    compound ("native_to_bool", [value], none) = true := by
  have plain : family "native_to_bool" = "native_to_bool" := by decide
  simp [compound, plain]

private theorem gate_parts (opcode : String) :
    family ("typed_bool:" ++ opcode) = "typed_bool" ∧
      detail ("typed_bool:" ++ opcode) = opcode := by
  have parts := tagged opcode "typed_bool" (by decide)
  have spelled : "typed_bool" ++ ":" = "typed_bool:" := by decide
  rwa [spelled] at parts

private theorem compound_gate (opcode : String) (operands : List String) :
    compound ("typed_bool:" ++ opcode, operands, none) = true := by
  simp [compound, (gate_parts opcode).1]

/-- Undo a hit on a Bool conversion. -/
private theorem native_unshares {layout : String → Json} {before after later : List Json}
    {value : String} {yes no old yes' no' new : Nat}
    (yesRow : keyRow layout ("load_constant:Bool", ["0x01"], none) [freshName yes] ∈ before)
    (noRow : keyRow layout ("load_constant:Bool", ["0x00"], none) [freshName no] ∈ before)
    (select : keyRow layout ("cond_select", [value, freshName yes, freshName no], none)
      [freshName old] ∈ before)
    (nodup : [yes', no', new].Nodup)
    (unused : ∀ raw ∈ before ++ after, ∀ made ∈ [yes', no', new], freshName made ∉ mentions raw)
    (moved : Each (Rerouted [(old, new)]) after later) :
    Unshares (before ++ after) (before ++
      [keyRow layout ("load_constant:Bool", ["0x01"], none) [freshName yes'],
        keyRow layout ("load_constant:Bool", ["0x00"], none) [freshName no'],
        keyRow layout ("cond_select", [value, freshName yes', freshName no'], none)
          [freshName new]] ++ later) := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true,
    List.nodup_nil, and_true] at nodup
  have quiet : ∀ (operand : String) (made new : Nat), made ≠ new → freshName new ∉ mentions
      (keyRow layout ("load_constant:Bool", [operand], none) [freshName made]) := by
    intro operand made new different shown
    have parts := constant_row layout (freshName made) [operand] "Bool"
    rw [show ("load_constant:" ++ "Bool" : String) = "load_constant:Bool" by decide] at parts
    rw [parts] at shown
    have inside := mentions_instruction shown
    simp [fieldTexts] at inside
    rw [texts_string] at inside
    simp at inside
    exact fresh_apart different inside.symm
  have selectBody : ∀ yes no, keyBody layout ("cond_select", [value, yes, no], none) =
      some ⟨"cond_select", [("bit", toJson value), ("a", toJson yes), ("b", toJson no)],
        false⟩ := by
    intro yes no
    have plain : family "cond_select" = "cond_select" := by decide
    simp only [keyBody, plain]
    rfl
  refine Unshares.trans (key_copies (boolConstant_body layout "0x01") yesRow
    (fun raw member => unused raw member yes' (by simp)) (kept _ after)) ?_
  rw [List.append_cons]
  refine Unshares.trans (key_copies (new := no') (boolConstant_body layout "0x00")
    (List.mem_append_left _ noRow) ?_ (kept _ after)) ?_
  · intro raw member
    rcases List.mem_append.mp member with front | back
    · rcases List.mem_append.mp front with old | copy
      · exact unused raw (List.mem_append_left _ old) no' (by simp)
      · rw [List.mem_singleton.mp copy]
        exact quiet _ _ _ nodup.1.1
    · exact unused raw (List.mem_append_right _ back) no' (by simp)
  rw [List.append_cons]
  refine Unshares.trans (key_copies (new := new) (selectBody _ _)
    (List.mem_append_left _ (List.mem_append_left _ select)) ?_ moved) ?_
  · intro raw member
    rcases List.mem_append.mp member with front | back
    · rcases List.mem_append.mp front with front | copy
      · rcases List.mem_append.mp front with old | copy
        · exact unused raw (List.mem_append_left _ old) new (by simp)
        · rw [List.mem_singleton.mp copy]
          exact quiet _ _ _ nodup.1.2
      · rw [List.mem_singleton.mp copy]
        exact quiet _ _ _ nodup.2
    · exact unused raw (List.mem_append_right _ back) new (by simp)
  have shape : ∀ rows : List Json, before ++
      [keyRow layout ("load_constant:Bool", ["0x01"], none) [freshName yes'],
        keyRow layout ("load_constant:Bool", ["0x00"], none) [freshName no'],
        keyRow layout ("cond_select", [value, freshName yes', freshName no'], none)
          [freshName new]] ++ rows = before ++
      [keyRow layout ("load_constant:Bool", ["0x01"], none) [freshName yes']] ++
      [keyRow layout ("load_constant:Bool", ["0x00"], none) [freshName no']] ++
      keyRow layout ("cond_select", [value, freshName yes', freshName no'], none)
          [freshName new] :: rows := by simp
  rw [shape]
  refine Unshares.trans (key_switches (old := yes) (new := yes') (boolConstant_body layout "0x01")
    (List.mem_append_left _ (List.mem_append_left _ yesRow)) (by simp)
    (later := keyRow layout ("cond_select", [value, freshName yes', freshName no], none)
      [freshName new] :: later) (.cons ?_ (kept _ later)))
    (key_switches (old := no) (new := no') (boolConstant_body layout "0x00")
      (List.mem_append_left _ (List.mem_append_left _ noRow)) (by simp)
      (.cons ?_ (kept _ later)))
  · rw [select_row, select_row]
    exact .row (.cons (.inl rfl) (.cons (moved_operand "a" (by decide) (by simp))
      (.cons (.inl rfl) (.cons (.inl rfl) .nil))))
  · rw [select_row, select_row]
    exact .row (.cons (.inl rfl) (.cons (.inl rfl)
      (.cons (moved_operand "b" (by decide) (by simp)) (.cons (.inl rfl) .nil))))

/-- Undo a hit on a Bool gate. -/
private theorem gate_unshares {layout : String → Json} {before after later : List Json}
    {opcode left right : String} {result old result' new : Nat}
    (known : opcode ∈ ["and", "or", "xor"])
    (gate : instruction opcode [("inputs", toJson [left, right]),
      ("output", toJson (freshName result))] ∈ before)
    (encoded : keyRow layout ("encode_byte", [freshName result], none) [freshName old] ∈ before)
    (nodup : [result', new].Nodup)
    (unused : ∀ raw ∈ before ++ after, ∀ made ∈ [result', new], freshName made ∉ mentions raw)
    (moved : Each (Rerouted [(old, new)]) after later) :
    Unshares (before ++ after) (before ++ [instruction opcode [("inputs", toJson [left, right]),
        ("output", toJson (freshName result'))],
      keyRow layout ("encode_byte", [freshName result'], none) [freshName new]] ++ later) := by
  let body : Body := ⟨opcode, [("inputs", toJson [left, right])], false⟩
  have plain : body.Plain := by
    constructor
    · exact (by decide : ∀ name ∈ ["and", "or", "xor"],
        name ∉ ["public_input", "private_input", "impact", "output"]) opcode known
    · intro entry member
      rw [List.mem_singleton.mp member]
      show ("inputs" : String) ∉ _
      decide
  have filled : ∀ out, instruction opcode [("inputs", toJson [left, right]),
      ("output", toJson out)] = body.row [out] := fun _ => rfl
  have operand : ∀ out, ∀ name ∈ [left, right], name ∈ mentions (body.row [out]) := by
    intro out name member
    refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨"inputs", by decide, ?_⟩)
    have found : field (body.row [out]) "inputs" = some (toJson [left, right]) := by
      unfold Body.row instruction
      rw [field_mkObj]
      simp [body]
    rw [found, Option.bind_some, texts_list]
    exact member
  have encodeBody : ∀ name, keyBody layout ("encode_byte", [name], none) =
      some ⟨"encode", [("input", toJson name)], true⟩ := by
    intro name
    have plain : family "encode_byte" = "encode_byte" := by decide
    simp only [keyBody, plain]
    rfl
  rw [filled] at gate ⊢
  have different : result' ≠ new := by simpa using nodup
  refine Unshares.trans (copy_unshares (olds := [result]) (news := [result']) plain (fun _ => rfl)
    rfl (by simp) gate (fun raw member made here => unused raw member made
      (List.mem_singleton.mp here ▸ by simp)) (kept _ after)) ?_
  rw [List.append_cons]
  refine Unshares.trans (key_copies (new := new) (encodeBody _)
    (List.mem_append_left _ encoded) ?_ moved) ?_
  · intro raw member
    rcases List.mem_append.mp member with front | back
    · rcases List.mem_append.mp front with old | copy
      · exact unused raw (List.mem_append_left _ old) new (by simp)
      · rw [List.mem_singleton.mp copy]
        intro shown
        have inside := mentions_instruction (op := opcode)
          (fields := [("inputs", toJson [left, right]),
            ("output", toJson (freshName result'))]) shown
        simp [fieldTexts, texts_string, texts_list] at inside
        have clear := unused _ (List.mem_append_left _ gate) new (by simp)
        rcases inside with same | same | same
        · exact clear (same ▸ operand _ left (by simp))
        · exact clear (same ▸ operand _ right (by simp))
        · exact fresh_apart different same.symm
    · exact unused raw (List.mem_append_right _ back) new (by simp)
  have shape : ∀ rows : List Json, before ++ [body.row [freshName result'],
      keyRow layout ("encode_byte", [freshName result'], none) [freshName new]] ++ rows =
      before ++ [body.row [freshName result']] ++
        keyRow layout ("encode_byte", [freshName result'], none) [freshName new] :: rows := by simp
  rw [shape]
  refine .switch ⟨⟨before ++ [body.row ([result'].map freshName)], _, _, body, [result], [result'],
    rfl, rfl, plain, fun _ => rfl, rfl, List.mem_append_left _ gate, by simp,
    .cons ?_ (kept _ later)⟩⟩ (.refl _)
  rw [encodeByte_row, encodeByte_row]
  exact .row (.cons (moved_operand "input" (by decide) (by simp)) (.cons (.inl rfl) .nil))

private theorem compound_point (operands : List String) :
    compound ("from_coordinates_jubjub", operands, none) = true := by
  have plain : family "from_coordinates_jubjub" = "from_coordinates_jubjub" := by decide
  simp [compound, plain]

/-- Undo a hit on a Jubjub reconstruction, with its coordinate row and both
equality checks. The evaluator may treat the reconstruction in any way that
depends on `x` and `y` alone. -/
private theorem point_unshares {layout : String → Json} {before after later : List Json}
    {x y : String} {old actualX actualY new newX newY : Nat}
    (rebuilt : keyRow layout ("from_coordinates_jubjub", [x, y], none) [freshName old] ∈ before)
    (opened : instruction "into_coordinates" [("point", toJson (freshName old)),
      ("outputs", toJson [freshName actualX, freshName actualY])] ∈ before)
    (xCheck : instruction "constrain_eq" [("a", toJson x), ("b", toJson (freshName actualX))] ∈
      before)
    (yCheck : instruction "constrain_eq" [("a", toJson y), ("b", toJson (freshName actualY))] ∈
      before)
    (nodup : [new, newX, newY].Nodup)
    (unused : ∀ raw ∈ before ++ after, ∀ made ∈ [new, newX, newY], freshName made ∉ mentions raw)
    (moved : Each (Rerouted [(old, new)]) after later) :
    Unshares (before ++ after) (before ++
      [keyRow layout ("from_coordinates_jubjub", [x, y], none) [freshName new],
        instruction "into_coordinates" [("point", toJson (freshName new)),
          ("outputs", toJson [freshName newX, freshName newY])],
        instruction "constrain_eq" [("a", toJson x), ("b", toJson (freshName newX))],
        instruction "constrain_eq" [("a", toJson y), ("b", toJson (freshName newY))]] ++
      later) := by
  let open' : Body := ⟨"into_coordinates", [("point", toJson (freshName old))], true⟩
  have openPlain : open'.Plain := by
    constructor
    · show "into_coordinates" ∉ _
      decide
    · intro entry member
      rw [List.mem_singleton.mp member]
      show ("point" : String) ∉ _
      decide
  have openRow : ∀ outs : List String, instruction "into_coordinates"
      [("point", toJson (freshName old)), ("outputs", toJson outs)] = open'.row outs := fun _ => rfl
  have pointBody : keyBody layout ("from_coordinates_jubjub", [x, y], none) =
      some ⟨"from_coordinates", [("inputs", toJson [x, y])], false⟩ := by
    have plain : family "from_coordinates_jubjub" = "from_coordinates_jubjub" := by decide
    simp only [keyBody, plain]
  have operand : ∀ name ∈ [x, y], name ∈
      mentions (keyRow layout ("from_coordinates_jubjub", [x, y], none) [freshName old]) := by
    intro name member
    refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨"inputs", by decide, ?_⟩)
    have found : field (keyRow layout ("from_coordinates_jubjub", [x, y], none) [freshName old])
        "inputs" = some (toJson [x, y]) := by
      rw [jubjubPoint_row]
      unfold instruction
      rw [field_mkObj]
      simp
    rw [found, Option.bind_some, texts_list]
    exact member
  have quiet : ∀ left right : String, observed
      (instruction "constrain_eq" [("a", toJson left), ("b", toJson right)]) = false := by
    intro left right
    have op : opcode (instruction "constrain_eq" [("a", toJson left), ("b", toJson right)]) =
        some "constrain_eq" := by
      unfold opcode instruction
      rw [field_mkObj]
      simp
      rfl
    simp [observed, isInput, op]
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true,
    List.nodup_nil, and_true] at nodup
  let rebuilt' := keyRow layout ("from_coordinates_jubjub", [x, y], none) [freshName new]
  let opened' := open'.row [freshName newX, freshName newY]
  -- Copy both defining rows and repeat both checks, still over the old names.
  have copied : Unshares (before ++ after) (before ++ [rebuilt'] ++ opened' :: after) := by
    refine Unshares.trans (key_copies pointBody rebuilt
      (fun raw member => unused raw member new (by simp)) (kept _ after)) ?_
    rw [List.append_cons]
    refine copy_unshares (olds := [actualX, actualY]) (news := [newX, newY]) openPlain
      (fun impossible => Bool.noConfusion impossible) rfl (by simp [nodup.2])
      (List.mem_append_left _ (openRow _ ▸ opened)) ?_ (kept _ after)
    intro raw member made fresh
    have clear : ∀ raw ∈ before ++ after, freshName made ∉ mentions raw := fun raw member =>
      unused raw member made (List.mem_cons_of_mem _ fresh)
    rcases List.mem_append.mp member with front | back
    · rcases List.mem_append.mp front with old | copy
      · exact clear raw (List.mem_append_left _ old)
      · rw [List.mem_singleton.mp copy, jubjubPoint_row]
        intro shown
        have inside := mentions_instruction shown
        simp [fieldTexts, texts_string, texts_list] at inside
        have both := clear _ (List.mem_append_left _ rebuilt)
        rcases inside with same | same | same
        · rw [same] at both
          exact both (operand x (by simp))
        · rw [same] at both
          exact both (operand y (by simp))
        · have equal := ScalarInstructionEncoding.fresh_name_injective same
          simp only [List.mem_cons, List.not_mem_nil, or_false] at fresh
          rcases fresh with rfl | rfl
          · exact nodup.1.1 equal.symm
          · exact nodup.1.2 equal.symm
    · exact clear raw (List.mem_append_right _ back)
  let check (left right : String) := instruction "constrain_eq"
    [("a", toJson left), ("b", toJson right)]
  let base := before ++ [rebuilt'] ++ [opened']
  have inside : ∀ raw ∈ before, raw ∈ base := fun raw member =>
    List.mem_append_left _ (List.mem_append_left _ member)
  have second : Unshares (base ++ after) (base ++ check y (freshName actualY) :: after) :=
    .again ⟨⟨base, after, _, rfl, rfl, inside _ yCheck, quiet _ _⟩⟩ (.refl _)
  have first : Unshares (base ++ check y (freshName actualY) :: after)
      (base ++ check x (freshName actualX) :: check y (freshName actualY) :: after) :=
    .again ⟨⟨base, _, _, rfl, rfl, inside _ xCheck, quiet _ _⟩⟩ (.refl _)
  -- Point the checks at the new coordinates, then everything else at the new point.
  have coordinate : ∀ (left : String) (old new : Nat),
      (old, new) ∈ [actualX, actualY].zip [newX, newY] →
      Rerouted ([actualX, actualY].zip [newX, newY]) (check left (freshName old))
        (check left (freshName new)) := fun left old new pair =>
    .row (.cons (.inl rfl) (.cons (moved_operand "b" (by decide) pair) .nil))
  have switched : Unshares
      (base ++ check x (freshName actualX) :: check y (freshName actualY) :: after)
      (base ++ check x (freshName newX) :: check y (freshName newY) :: after) :=
    .switch ⟨⟨base, _, _, open', [actualX, actualY], [newX, newY], rfl, rfl, openPlain,
      fun impossible => Bool.noConfusion impossible, rfl, inside _ (openRow _ ▸ opened),
      List.mem_append_right _ (List.mem_singleton.mpr rfl),
      .cons (coordinate x _ _ (by simp)) (.cons (coordinate y _ _ (by simp)) (kept _ after))⟩⟩
      (.refl _)
  have last : Unshares
      ((before ++ [rebuilt']) ++ opened' :: check x (freshName newX) ::
        check y (freshName newY) :: after)
      ((before ++ [rebuilt']) ++ instruction "into_coordinates"
          [("point", toJson (freshName new)), ("outputs", toJson [freshName newX, freshName newY])]
        :: check x (freshName newX) :: check y (freshName newY) :: later) :=
    key_switches (old := old) (new := new) pointBody (List.mem_append_left _ rebuilt)
      (List.mem_append_right _ (List.mem_singleton.mpr rfl))
      (.cons (.row (.cons (moved_operand "point" (by decide) (by simp)) (.cons (.inl rfl) .nil)))
        (.cons (.refl _ _) (.cons (.refl _ _) moved)))
  have join : ∀ rows, base ++ rows = (before ++ [rebuilt']) ++ opened' :: rows := fun rows => by
    simp [base]
  rw [← join] at copied last
  have all := copied.trans (second.trans (first.trans (switched.trans last)))
  simpa only [rebuilt', check, List.append_assoc, List.cons_append, List.nil_append] using all

/-- A miss on `key` hands out `count` names, wherever the allocator stands. So a
statement about every miss is never empty. -/
def Misses (layout : String → Json) (key : Zkir.ExpressionKey) (count : Nat) : Prop :=
  ∀ next, ∃ copies made news, Emission layout key copies made news ∧ news.length = count ∧
    made.Nodup ∧ (∀ new ∈ made, next ≤ new) ∧ ∀ raw ∈ copies, Built raw

private theorem keyRow_built {layout : String → Json} {key : Zkir.ExpressionKey}
    {outs : List String} (real : keyRow layout key outs ≠ Json.null) (others : List String) :
    Built (keyRow layout key others) := by
  cases found : keyBody layout key with
  | none => exact absurd (by simp [keyRow, found]) real
  | some body => exact ⟨body.op, _, by simp only [keyRow, found]; rfl⟩

private theorem misses_row {layout : String → Json} {key : Zkir.ExpressionKey}
    {outs : List String} (simple : compound key = false)
    (real : keyRow layout key outs ≠ Json.null) (count : Nat) : Misses layout key count :=
  fun next => ⟨_, List.range' next count, _, .row simple, List.length_range', List.nodup_range',
    fun new member => (List.mem_range'_1.mp member).1, fun raw member => by
      rw [List.mem_singleton.mp member]
      exact keyRow_built real _⟩

private theorem misses_native {layout : String → Json} {value : String} :
    Misses layout ("native_to_bool", [value], none) 1 := fun next =>
  ⟨_, _, _, .nativeToBool (yes := next) (no := next + 1) (out := next + 2), rfl, by simp,
    by simp, by
      simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
      exact ⟨⟨_, _, constant_row _ _ _ "Bool"⟩, ⟨_, _, constant_row _ _ _ "Bool"⟩,
        ⟨_, _, select_row _ _ _ _ _⟩⟩⟩

private theorem misses_gate {layout : String → Json} {opcode left right : String}
    (known : opcode ∈ ["and", "or", "xor"]) :
    Misses layout ("typed_bool:" ++ opcode, [left, right], none) 1 := fun next =>
  ⟨_, _, _, .boolGate known (result := next) (out := next + 1), rfl, by simp, by simp, by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨⟨_, _, rfl⟩, ⟨_, _, encodeByte_row _ _ _⟩⟩⟩

private theorem misses_point {layout : String → Json} {x y : String} :
    Misses layout ("from_coordinates_jubjub", [x, y], none) 1 := fun next =>
  ⟨_, _, _, .jubjubPoint (out := next) (actualX := next + 1) (actualY := next + 2), rfl,
    by simp, by simp, by
      simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
      exact ⟨⟨_, _, jubjubPoint_row _ _ _ _⟩, ⟨_, _, rfl⟩, ⟨_, _, rfl⟩, ⟨_, _, rfl⟩⟩⟩

/-- Undoing one cache hit. `state` is the lowering state at the hit, `after` is
everything emitted later. A miss would have emitted `copies` under new names and
sent the later uses there instead. -/
theorem hit_unshares {layout : String → Json} {state : LowerState} {key : Zkir.ExpressionKey}
    {out : String} (justified : Justified layout state key out) (named : Named out) :
    ∃ olds : List Nat, (olds[position key]?).map freshName = some out ∧
      Misses layout key olds.length ∧ ∀ {copies after later : List Json} {made news : List Nat},
        Emission layout key copies made news → news.length = olds.length → made.Nodup →
        (∀ raw ∈ state.instructions.toList ++ after, ∀ new ∈ made, freshName new ∉ mentions raw) →
        Each (Rerouted (olds.zip news)) after later →
        Unshares (state.instructions.toList ++ after)
          (state.instructions.toList ++ copies ++ later) := by
  obtain ⟨old, rfl⟩ := named
  cases justified with
  | row simple real names slot emitted =>
    obtain ⟨outs, rfl⟩ := indexes names
    have place : outs[position key]? = some old := by
      rw [List.getElem?_map] at slot
      cases found : outs[position key]? with
      | none => simp [found] at slot
      | some index =>
        simp only [found, Option.map_some, Option.some.injEq] at slot
        rw [ScalarInstructionEncoding.fresh_name_injective slot]
    obtain ⟨olds, first, undo⟩ := key_unshares real place emitted
    refine ⟨olds, by rw [first]; rfl, misses_row simple real _,
      fun miss length nodup unused moved => ?_⟩
    cases miss with
    | row _ =>
      rw [List.append_assoc]
      exact undo length nodup unused moved
    | nativeToBool => simp [compound_native] at simple
    | boolGate => simp [compound_gate] at simple
    | jubjubPoint => simp [compound_point] at simple
  | nativeToBool yesNamed noNamed yesRow noRow emitted =>
    obtain ⟨yes, rfl⟩ := yesNamed
    obtain ⟨no, rfl⟩ := noNamed
    have plain : family "native_to_bool" = "native_to_bool" := by decide
    refine ⟨[old], by simp [position, plain], misses_native,
      fun miss length nodup unused moved => ?_⟩
    generalize spelled : ("native_to_bool", _, _) = key at miss
    cases miss with
    | row simple => rw [← spelled, compound_native] at simple; cases simple
    | nativeToBool =>
      cases spelled
      exact native_unshares yesRow noRow emitted nodup unused moved
    | boolGate =>
      have clash := congrArg (family ·.1) spelled
      simp only [plain, (gate_parts _).1] at clash
      exact absurd clash (by decide)
    | jubjubPoint => exact absurd (congrArg Prod.fst spelled) (by simp)
  | boolGate known gateNamed gate emitted =>
    rename_i opcode left right result
    obtain ⟨result, rfl⟩ := gateNamed
    refine ⟨[old], by simp [position, (gate_parts _).1], misses_gate known,
      fun miss length nodup unused moved => ?_⟩
    generalize spelled : ("typed_bool:" ++ opcode, _, _) = key at miss
    cases miss with
    | row simple => rw [← spelled, compound_gate] at simple; cases simple
    | nativeToBool =>
      have clash := congrArg (family ·.1) spelled
      have plain : family "native_to_bool" = "native_to_bool" := by decide
      simp only [plain, (gate_parts _).1] at clash
      exact absurd clash (by decide)
    | jubjubPoint =>
      have clash := congrArg (family ·.1) spelled
      have plain : family "from_coordinates_jubjub" = "from_coordinates_jubjub" := by decide
      simp only [plain, (gate_parts _).1] at clash
      exact absurd clash (by decide)
    | boolGate known =>
      have same := congrArg (detail ·.1) spelled
      simp only [(gate_parts _).2] at same
      subst same
      cases spelled
      exact gate_unshares known gate emitted nodup unused moved
  | jubjubPoint xNamed yNamed rebuilt opened xCheck yCheck =>
    obtain ⟨actualX, rfl⟩ := xNamed
    obtain ⟨actualY, rfl⟩ := yNamed
    have plain : family "from_coordinates_jubjub" = "from_coordinates_jubjub" := by decide
    refine ⟨[old], by simp [position, plain], misses_point,
      fun miss length nodup unused moved => ?_⟩
    generalize spelled : ("from_coordinates_jubjub", _, _) = key at miss
    cases miss with
    | row simple => rw [← spelled, compound_point] at simple; cases simple
    | nativeToBool => exact absurd (congrArg Prod.fst spelled) (by simp)
    | boolGate =>
      have clash := congrArg (family ·.1) spelled
      simp only [plain, (gate_parts _).1] at clash
      exact absurd clash (by decide)
    | jubjubPoint =>
      cases spelled
      exact point_unshares rebuilt opened xCheck yCheck nodup unused moved

end Noctium.Verification.ReuseExact
