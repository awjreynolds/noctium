import Noctium.Verification.LedgerInstructionCells

namespace Noctium.Verification.LedgerInstructionLayouts

open LedgerInstruction LedgerInstructionCells EvaluatedBounds
open Backend.Impact (Scalar Aligned Op alignedByteChunkCount ledgerFieldPayloads)

private def alignmentTag : Option Nat → Scalar
  | some width => .native width
  | none => .native (Field.modulus - 2)

private def recordTags : LedgerFieldExpr → List Scalar
  | .mk (.bytes 0) value => [.letE "_noctium_empty_bytes" value (.native 0)]
  | .mk (.bytes length) _ => [.native length]
  | .mk .opaqueBytes _ => [.native (Field.modulus - 1)]
  | .mk .opaqueString _ => [.native (Field.modulus - 1)]
  | .mk .jubjubPoint _ => List.replicate 2 (.native (Field.modulus - 2))
  | .mk (.foreign kind) _ => kind.fieldWidths.map alignmentTag
  | .mk ty _ => [alignmentTag ty.storedWidth]

private def atomCount : LedgerFieldExpr → Nat
  | .mk .jubjubPoint _ => 2
  | .mk (.foreign kind) _ => kind.encodedFieldCount
  | _ => 1

private def recordFields (values : List LedgerFieldExpr) : List Scalar :=
  if values.all (fun value => value.ty == .native) then
    let payload := values.flatMap ledgerFieldPayloads
    [.native payload.length] ++ List.replicate payload.length (.native (Field.modulus - 2)) ++ payload
  else
    [.native (values.foldl (fun count value => count + atomCount value) 0)] ++
      values.flatMap recordTags ++ values.flatMap ledgerFieldPayloads

private theorem record_group (schema : Lean.Json) (values : List LedgerFieldExpr) :
    (Op.popeqFields schema values).fieldGroups = [[.native 0x0c] ++ recordFields values] := rfl

private abbrev fieldPart (value : Scalar) : Part := ⟨.native (Field.modulus - 2), [value]⟩

private abbrev compressPart (value : Scalar) : Part := ⟨.native (Field.modulus - 1), [value]⟩

private abbrev limbPart (kind : Foreign.Kind) (value : Expr (.foreign kind)) (index : Nat) : Part :=
  ⟨alignmentTag (kind.fieldWidths[index]?.getD none), [.foreignEncodedField value index]⟩

private def bytesPart : (length : Nat) → Expr (.bytes length) → Part
  | 0, value => ⟨.letE "_noctium_empty_bytes" value (.native 0), []⟩
  | length + 1, value => ⟨.native (length + 1),
      (List.range (alignedByteChunkCount (length + 1))).map (.bytesField value)⟩

private def recordParts : LedgerFieldExpr → List Part
  | .mk .native value => [fieldPart value]
  | .mk .bool value => [⟨.native 1, [.select value (.native 1) (.native 0)]⟩]
  | .mk (.uint maximum) value =>
      [⟨.native (Nat.log2 maximum / 8 + 1), [.cast .native value]⟩]
  | .mk (.bytes length) value => [bytesPart length value]
  | .mk .opaqueBytes value => [compressPart (.opaqueBytesProjection value)]
  | .mk .opaqueString value => [compressPart (.opaqueStringProjection value)]
  | .mk .jubjubScalar value => [fieldPart (.jubjubScalarToNative value)]
  | .mk .jubjubPoint value =>
      [fieldPart (.jubjubCoordinate value 0), fieldPart (.jubjubCoordinate value 1)]
  | .mk (.foreign kind) value => (List.range kind.encodedFieldCount).map (limbPart kind value)

private theorem parts_shape (value : LedgerFieldExpr) :
    (recordParts value).map (·.tag) = recordTags value ∧
      (recordParts value).flatMap (·.payload) = ledgerFieldPayloads value ∧
      (recordParts value).length = atomCount value := by
  obtain ⟨ty, value⟩ := value
  cases ty with
  | bytes length => cases length <;> simp [recordParts, bytesPart, recordTags, ledgerFieldPayloads, atomCount]; rfl
  | «foreign» kind => rcases kind with c | c | c <;> cases c <;> exact ⟨rfl, rfl, rfl⟩
  | _ => exact ⟨rfl, rfl, rfl⟩

variable {ctx : EvalContext} {env : EvalEnv}

theorem bit_word {condition : Expr .bool} {word : Nat} (modulus : ctx.modulus = Field.modulus)
    (evaluated : (Expr.select condition (.native 1) (.native 0)).eval ctx env = .ok word) :
    word ≤ 1 := by
  rw [Expr.eval] at evaluated
  obtain ⟨_, _, evaluated⟩ := bind_ok.mp evaluated
  obtain ⟨_, one, evaluated⟩ := bind_ok.mp evaluated
  obtain ⟨_, two, evaluated⟩ := bind_ok.mp evaluated
  obtain ⟨rfl, _⟩ := native_eval modulus one
  obtain ⟨rfl, _⟩ := native_eval modulus two
  cases Except.ok.inj evaluated
  split <;> decide

theorem cast_word {maximum word : Nat} {value : Expr (.uint maximum)}
    (modulus : ctx.modulus = Field.modulus)
    (evaluated : (Expr.cast .native value).eval ctx env = .ok word) :
    maximum ≤ ScalarPolicy.maxUint ∧ word ≤ maximum := by
  rw [Expr.eval] at evaluated
  obtain ⟨_, inner, evaluated⟩ := bind_ok.mp evaluated
  obtain ⟨_, same, evaluated⟩ := bind_ok.mp evaluated
  cases Except.ok.inj same
  have fits := eval_fits modulus value inner
  obtain ⟨_, rfl⟩ := number_fits evaluated
  exact ⟨fits.1, fits.2.1⟩

private theorem limb_part (modulus : ctx.modulus = Field.modulus) (kind : Foreign.Kind)
    (value : Expr (.foreign kind)) (index : Nat) :
    (limbPart kind value index).Reads ctx env := by
  cases wide : kind.fieldWidths[index]? with
  | none => simp only [limbPart, wide]; exact field_part modulus _
  | some width =>
    cases width with
    | none => simp only [limbPart, wide]; exact field_part modulus _
    | some width =>
      have bounds : 0 < width ∧ width ≤ 31 := by
        rcases kind with c | c | c <;> cases c <;> match index with
          | 0 | 1 | 2 | 3 | 4 | _ + 5 => cases wide <;> decide
      simp only [limbPart, wide]
      refine width_part modulus bounds.1 bounds.2 fun word evaluated => ?_
      rw [Expr.eval] at evaluated
      obtain ⟨_, _, evaluated⟩ := bind_ok.mp evaluated
      obtain ⟨fields, encoded, evaluated⟩ := bind_ok.mp evaluated
      split at evaluated
      · next found =>
        split at evaluated
        · cases Except.ok.inj evaluated
          exact limbs_fit encoded index width _ wide found
        · cases evaluated
      · cases evaluated

private theorem sized_bytes_part (modulus : ctx.modulus = Field.modulus) {length : Nat}
    (small : length < 2 ^ 32) (value : Expr (.bytes length)) :
    (bytesPart length value).Reads ctx env := by
  cases length with
  | zero => exact empty_part modulus _ value
  | succ length => exact bytes_part modulus small value

private theorem uint_part (modulus : ctx.modulus = Field.modulus) {maximum : Nat}
    (value : Expr (.uint maximum)) (evaluates : ∃ word, (Expr.cast .native value).eval ctx env = .ok word) :
    (⟨.native (Nat.log2 maximum / 8 + 1), [.cast .native value]⟩ : Part).Reads ctx env := by
  obtain ⟨_, evaluated⟩ := evaluates
  have bounded := (cast_word modulus evaluated).1
  have width : Nat.log2 maximum < 248 := by
    by_cases zero : maximum = 0
    · simp [zero]
    · exact (Nat.log2_lt zero).mpr (Nat.lt_of_le_of_lt bounded (by decide))
  refine width_part modulus (by omega) (by omega) fun word evaluated => ?_
  refine Nat.lt_of_le_of_lt (cast_word modulus evaluated).2 ?_
  refine Nat.lt_of_lt_of_le Nat.lt_log2_self ?_
  rw [show (256 : Nat) = 2 ^ 8 from rfl, ← Nat.pow_mul]
  exact Nat.pow_le_pow_right (by decide) (by omega)

def Sized : LedgerFieldExpr → Prop
  | .mk (.bytes length) _ => length < 2 ^ 32
  | _ => True

private theorem record_part (modulus : ctx.modulus = Field.modulus) (value : LedgerFieldExpr)
    (sized : Sized value) (filled : ∃ words, Evaluates ctx env (ledgerFieldPayloads value) words) :
    ∀ part ∈ recordParts value, part.Reads ctx env := by
  obtain ⟨ty, value⟩ := value
  intro part inside
  cases ty with
  | bytes length =>
    cases List.mem_singleton.mp inside
    exact sized_bytes_part modulus sized value
  | «foreign» kind =>
    obtain ⟨index, _, rfl⟩ := List.mem_map.mp inside
    exact limb_part modulus kind value index
  | uint maximum =>
    cases List.mem_singleton.mp inside
    obtain ⟨_, filled⟩ := filled
    obtain ⟨word, evaluated, _⟩ := evaluates_one.mp filled
    exact uint_part modulus value ⟨word, evaluated⟩
  | bool =>
    cases List.mem_singleton.mp inside
    exact width_part modulus (by decide) (by decide) fun word evaluated =>
      Nat.lt_of_le_of_lt (bit_word modulus evaluated) (by decide)
  | jubjubPoint =>
    rcases List.mem_cons.mp inside with rfl | inside
    · exact field_part modulus _
    · cases List.mem_singleton.mp inside
      exact field_part modulus _
  | opaqueBytes | opaqueString =>
    cases List.mem_singleton.mp inside
    exact compress_part modulus _
  | native | jubjubScalar =>
    cases List.mem_singleton.mp inside
    exact field_part modulus _

private theorem filled_member {items : List α} {payload : α → List Scalar} {words : List Nat}
    (filled : Evaluates ctx env (items.flatMap payload) words) {item : α} (inside : item ∈ items) :
    ∃ words, Evaluates ctx env (payload item) words := by
  induction items generalizing words with
  | nil => cases inside
  | cons first items ih =>
    obtain ⟨_, _, one, more, _⟩ := evaluates_append.mp filled
    rcases List.mem_cons.mp inside with rfl | inside
    · exact ⟨_, one⟩
    · exact ih more inside

private theorem count_atoms (values : List LedgerFieldExpr) (start : Nat) :
    values.foldl (fun count value => count + atomCount value) start =
      start + (values.flatMap recordParts).length := by
  induction values generalizing start with
  | nil => rfl
  | cons value values ih =>
    rw [List.foldl_cons, ih, List.flatMap_cons, List.length_append, (parts_shape value).2.2,
      Nat.add_assoc]

def atoms (values : List LedgerFieldExpr) : Nat := (values.flatMap recordParts).length

private theorem natives_read (modulus : ctx.modulus = Field.modulus) (values : List Scalar)
    (small : values.length < 2 ^ 32) :
    ReadsAs ctx env cell
      (.native values.length :: List.replicate values.length (.native (Field.modulus - 2)) ++ values) := by
  have shape : (.native values.length :: List.replicate values.length (.native (Field.modulus - 2)) ++
      values : List Scalar) = .native (values.map fieldPart).length ::
        (values.map fieldPart).map (·.tag) ++ (values.map fieldPart).flatMap (·.payload) := by
    simp [Function.comp_def, List.flatMap_map, List.map_const']
  rw [shape]
  refine cell_reads modulus (fun part inside => ?_) (by simpa using small)
  obtain ⟨value, _, rfl⟩ := List.mem_map.mp inside
  exact field_part modulus value

private theorem record_reads (modulus : ctx.modulus = Field.modulus) (values : List LedgerFieldExpr)
    (sized : ∀ value ∈ values, Sized value) (small : atoms values < 2 ^ 32) :
    ReadsAs ctx env cell (recordFields values) := by
  have payloads : values.flatMap ledgerFieldPayloads = (values.flatMap recordParts).flatMap (·.payload) := by
    simp only [List.flatMap_assoc, (parts_shape _).2.1]
  unfold recordFields
  split
  · next native =>
    refine natives_read modulus _ ?_
    have same : (values.flatMap ledgerFieldPayloads).length = atoms values := by
      rw [atoms, List.length_flatMap, List.length_flatMap]
      congr 1
      refine List.map_congr_left fun value inside => ?_
      have isNative := List.all_eq_true.mp native value inside
      obtain ⟨ty, value⟩ := value
      cases ty <;> first | rfl | cases isNative
    exact same ▸ small
  · have tags : values.flatMap recordTags = (values.flatMap recordParts).map (·.tag) := by
      simp only [List.map_flatMap, (parts_shape _).1]
    intro words evaluated
    rw [count_atoms, Nat.zero_add, tags, payloads] at evaluated
    obtain ⟨_, _, _, filled, _⟩ := evaluates_append.mp evaluated
    refine cell_reads modulus (fun part inside => ?_) small words evaluated
    obtain ⟨value, member, inside⟩ := List.mem_flatMap.mp inside
    rw [← payloads] at filled
    exact record_part modulus value (sized value member) (filled_member filled member) part inside

def Fitting : Aligned → Prop
  | .bytes length _ => length < 2 ^ 32
  | .nativeFields values => values.length < 2 ^ 32
  | .sized width value => 0 < width ∧ width ≤ 31 ∧
      ∀ (ctx : EvalContext) (env : EvalEnv) (word : Nat), ctx.modulus = Field.modulus →
        value.eval ctx env = .ok word → word < 256 ^ width
  | _ => True

private theorem one_part_reads (modulus : ctx.modulus = Field.modulus) {part : Part}
    (good : part.Reads ctx env) : ReadsAs ctx env cell ([.native 1, part.tag] ++ part.payload) := by
  have read := cell_reads (parts := [part]) modulus
    (fun other inside => List.mem_singleton.mp inside ▸ good) (by simp)
  simpa using read

theorem bytes_word (modulus : ctx.modulus = Field.modulus) {length index word : Nat}
    {value : Expr (.bytes length)}
    (evaluated : (Expr.bytesField value index).eval ctx env = .ok word) : word < 256 ^ 31 :=
  Nat.lt_of_lt_of_le (chunk_eval modulus evaluated)
    (Nat.pow_le_pow_right (by decide) (Nat.min_le_left ..))

theorem aligned_reads (modulus : ctx.modulus = Field.modulus) (value : Aligned)
    (fits : Fitting value) : ReadsAs ctx env cell value.fields := by
  cases value with
  | field value => exact one_part_reads modulus (field_part modulus value)
  | foreignKey kind value =>
    have read := cell_reads (ctx := ctx) (env := env)
      (parts := (List.range kind.encodedFieldCount).map (limbPart kind value)) modulus
      (fun part inside => by
        obtain ⟨index, _, rfl⟩ := List.mem_map.mp inside
        exact limb_part modulus kind value index)
      (by
        rw [List.length_map, List.length_range]
        rcases kind with c | c | c <;> cases c <;> decide)
    rcases kind with c | c | c <;> cases c <;> exact read
  | bit value =>
    refine one_part_reads modulus (part := ⟨.native 1, [.native (if value then 1 else 0)]⟩)
      (width_part modulus (by decide) (by decide) fun word evaluated => ?_)
    obtain ⟨rfl, _⟩ := native_eval modulus evaluated
    cases value <;> decide
  | bitExpr value =>
    exact one_part_reads modulus (part := ⟨.native 1, [.select value (.native 1) (.native 0)]⟩)
      (width_part modulus (by decide) (by decide) fun word evaluated =>
        Nat.lt_of_le_of_lt (bit_word modulus evaluated) (by decide))
  | bytes32 value => exact one_part_reads modulus (bytes_part modulus (by decide) value)
  | bytes length value =>
    have read := one_part_reads modulus (sized_bytes_part (ctx := ctx) (env := env) modulus fits value)
    cases length <;> exact read
  | compress value => exact one_part_reads modulus (compress_part modulus _)
  | compressString value => exact one_part_reads modulus (compress_part modulus _)
  | nativeFields values => exact natives_read modulus values fits
  | counter value =>
    exact one_part_reads modulus (part := ⟨.native 8, [.cast .native value]⟩)
      (width_part modulus (by decide) (by decide) fun word evaluated =>
        Nat.lt_of_le_of_lt (cast_word modulus evaluated).2 (by decide))
  | sized width value =>
    exact one_part_reads modulus (width_part modulus fits.1 fits.2.1 (fun word => fits.2.2 ctx env word modulus))

def FittingRecord (values : List LedgerFieldExpr) : Prop :=
  (∀ value ∈ values, Sized value) ∧ atoms values < 2 ^ 32

def recordSequence (values : List LedgerFieldExpr) : List Scalar :=
  ((Op.popeqFields .null values).fieldGroups.headD []).tail

theorem record_sequence_reads (modulus : ctx.modulus = Field.modulus) {values : List LedgerFieldExpr}
    (fits : FittingRecord values) : ReadsAs ctx env cell (recordSequence values) :=
  record_reads modulus values fits.1 fits.2

theorem empty_reads (modulus : ctx.modulus = Field.modulus) (name : String) (value : Expr (.bytes 0)) :
    ReadsAs ctx env cell [.native 1, .letE name value (.native 0)] :=
  one_part_reads modulus (empty_part modulus name value)

theorem amount_reads (modulus : ctx.modulus = Field.modulus) (value : Expr (.uint balanceMaximum)) :
    ReadsAs ctx env cell [.native 1, .native 16, .cast .native value] :=
  one_part_reads modulus (part := ⟨.native 16, [.cast .native value]⟩)
    (width_part modulus (by decide) (by decide) fun _ evaluated =>
      Nat.lt_of_le_of_lt (cast_word modulus evaluated).2 (by decide))

theorem bit_part (modulus : ctx.modulus = Field.modulus) (condition : Expr .bool) :
    (⟨.native 1, [.select condition (.native 1) (.native 0)]⟩ : Part).Reads ctx env :=
  width_part modulus (by decide) (by decide) fun _ evaluated =>
    Nat.lt_of_le_of_lt (bit_word modulus evaluated) (by decide)

private theorem chosen {condition : Expr .bool} {yes no : Scalar} {word bound : Nat}
    (first : ∀ word, yes.eval ctx env = .ok word → word < bound)
    (second : ∀ word, no.eval ctx env = .ok word → word < bound)
    (evaluated : (Expr.select condition yes no).eval ctx env = .ok word) : word < bound := by
  rw [Expr.eval] at evaluated
  obtain ⟨condition, _, evaluated⟩ := bind_ok.mp evaluated
  obtain ⟨left, one, evaluated⟩ := bind_ok.mp evaluated
  obtain ⟨right, two, evaluated⟩ := bind_ok.mp evaluated
  cases Except.ok.inj evaluated
  split
  · exact first left one
  · exact second right two

private theorem zero_word (modulus : ctx.modulus = Field.modulus) {bound : Nat} (positive : 0 < bound)
    (word : Nat) (evaluated : (Expr.native 0).eval ctx env = .ok word) : word < bound :=
  (native_eval modulus evaluated).1 ▸ positive

private theorem digest_part (modulus : ctx.modulus = Field.modulus) {first second : Scalar}
    (one : ∀ word, first.eval ctx env = .ok word → word < 256 ^ 1)
    (two : ∀ word, second.eval ctx env = .ok word → word < 256 ^ 31) :
    (⟨.native 32, [first, second]⟩ : Part).Reads ctx env := by
  intro tag words tagged filled
  obtain ⟨rfl, _⟩ := native_eval modulus tagged
  obtain ⟨a, _, evaluated, others, rfl⟩ := evaluates_cons.mp filled
  obtain ⟨b, last, rfl⟩ := evaluates_one.mp others
  have small := one a evaluated
  have large := two b last
  refine ⟨.bytes 32, ⟨.bytes 32, [a, b]⟩, fun _ => rfl, fun tail => ?_⟩
  simp [atom, Alignment.wordBounds, each, word, small, large]

theorem chosen_digest_part (modulus : ctx.modulus = Field.modulus) (condition : Expr .bool)
    (value : Expr (.bytes 32)) :
    (⟨.native 32, [.select condition (.bytesField value 0) (.native 0),
        .select condition (.bytesField value 1) (.native 0)]⟩ : Part).Reads ctx env ∧
      (⟨.native 32, [.select condition (.native 0) (.bytesField value 0),
        .select condition (.native 0) (.bytesField value 1)]⟩ : Part).Reads ctx env := by
  have first : ∀ word, (Expr.bytesField value 0).eval ctx env = .ok word → word < 256 ^ 1 :=
    fun word evaluated => chunk_eval modulus evaluated
  have second : ∀ word, (Expr.bytesField value 1).eval ctx env = .ok word → word < 256 ^ 31 :=
    fun word evaluated => chunk_eval modulus evaluated
  exact ⟨digest_part modulus
      (fun _ => chosen first (zero_word modulus (by decide)))
      (fun _ => chosen second (zero_word modulus (by decide))),
    digest_part modulus
      (fun _ => chosen (zero_word modulus (by decide)) first)
      (fun _ => chosen (zero_word modulus (by decide)) second)⟩

theorem zero_digest_part (modulus : ctx.modulus = Field.modulus) :
    (⟨.native 32, [.native 0, .native 0]⟩ : Part).Reads ctx env :=
  digest_part modulus (zero_word modulus (by decide)) (zero_word modulus (by decide))

theorem parts_cell (modulus : ctx.modulus = Field.modulus) {parts : List Part}
    (few : parts.length < 256) (good : ∀ part ∈ parts, part.Reads ctx env) :
    ReadsAs ctx env cell (.native parts.length :: parts.map (·.tag) ++ parts.flatMap (·.payload)) :=
  cell_reads modulus good (by omega)

end Noctium.Verification.LedgerInstructionLayouts
