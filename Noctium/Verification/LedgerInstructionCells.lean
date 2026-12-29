import Noctium.Backend.Impact.FieldGroups
import Noctium.Verification.EvaluatedBounds
import Noctium.Verification.LedgerInstruction

namespace Noctium.Verification.LedgerInstructionCells

open LedgerInstruction EvaluatedBounds
open Backend.Impact (Scalar)

def Reads (read : Read α) (input : List Nat) (value : α) : Prop :=
  ∀ tail, read (input ++ tail) = some (value, tail)

def Evaluates (ctx : EvalContext) (env : EvalEnv) (fields : List Scalar) (words : List Nat) : Prop :=
  fields.mapM (·.eval ctx env) = .ok words

variable {ctx : EvalContext} {env : EvalEnv}

theorem evaluates_nil {words : List Nat} : Evaluates ctx env [] words ↔ words = [] := by
  simp [Evaluates, pure, Except.pure, eq_comm]

theorem evaluates_cons {field : Scalar} {fields : List Scalar} {words : List Nat} :
    Evaluates ctx env (field :: fields) words ↔
      ∃ first rest, field.eval ctx env = .ok first ∧ Evaluates ctx env fields rest ∧
        words = first :: rest := by
  simp only [Evaluates, List.mapM_cons, bind_ok]
  constructor
  · rintro ⟨first, one, rest, many, same⟩
    exact ⟨first, rest, one, many, (Except.ok.inj same).symm⟩
  · rintro ⟨first, rest, one, many, rfl⟩
    exact ⟨first, one, rest, many, rfl⟩

theorem evaluates_append {left right : List Scalar} {words : List Nat} :
    Evaluates ctx env (left ++ right) words ↔
      ∃ first rest, Evaluates ctx env left first ∧ Evaluates ctx env right rest ∧
        words = first ++ rest := by
  induction left generalizing words with
  | nil => simp [evaluates_nil]
  | cons field left ih =>
    simp only [List.cons_append, evaluates_cons, ih]
    constructor
    · rintro ⟨first, _, one, ⟨middle, last, many, more, rfl⟩, rfl⟩
      exact ⟨first :: middle, last, ⟨first, middle, one, many, rfl⟩, more, rfl⟩
    · rintro ⟨_, last, ⟨first, middle, one, many, rfl⟩, more, rfl⟩
      exact ⟨first, middle ++ last, one, ⟨middle, last, many, more, rfl⟩, rfl⟩

theorem native_eval {number word : Nat} (modulus : ctx.modulus = Field.modulus)
    (same : (Expr.native number).eval ctx env = .ok word) : word = number ∧ number < Field.modulus := by
  rw [Expr.eval] at same
  split at same
  · next bound => exact ⟨(Except.ok.inj same).symm, modulus ▸ bound⟩
  · cases same

theorem word_reads {bound value : Nat} (small : value < bound) : Reads (word bound) [value] value := by
  intro tail
  simp [word, small]

theorem each_nil {read : α → Read β} : Reads (each read []) [] [] := fun _ => rfl

theorem each_cons {read : α → Read β} {item : α} {items : List α} {first rest : List Nat}
    {value : β} {values : List β} (one : Reads (read item) first value)
    (more : Reads (each read items) rest values) :
    Reads (each read (item :: items)) (first ++ rest) (value :: values) := by
  intro tail
  simp [each, List.append_assoc, one (rest ++ tail), more tail]

theorem many_nil {read : Read α} : Reads (many read 0) [] [] := fun _ => rfl

theorem many_cons {read : Read α} {count : Nat} {first rest : List Nat}
    {value : α} {values : List α} (one : Reads read first value)
    (more : Reads (many read count) rest values) :
    Reads (many read (count + 1)) (first ++ rest) (value :: values) := by
  intro tail
  simp [many, List.append_assoc, one (rest ++ tail), more tail]

structure Part where
  tag : Scalar
  payload : List Scalar

def Part.Reads (ctx : EvalContext) (env : EvalEnv) (part : Part) : Prop :=
  ∀ tag words, part.tag.eval ctx env = .ok tag → Evaluates ctx env part.payload words →
    ∃ kind value, LedgerInstructionCells.Reads alignment [tag] kind ∧
      LedgerInstructionCells.Reads (atom kind) words value

def ReadsAs (ctx : EvalContext) (env : EvalEnv) (read : Read α) (fields : List Scalar) : Prop :=
  ∀ words, Evaluates ctx env fields words → ∃ value, Reads read words value

private theorem parts_read {parts : List Part} (good : ∀ part ∈ parts, part.Reads ctx env)
    {tags words : List Nat} (tagged : Evaluates ctx env (parts.map (·.tag)) tags)
    (filled : Evaluates ctx env (parts.flatMap (·.payload)) words) :
    ∃ kinds values, Reads (many alignment parts.length) tags kinds ∧
      Reads (each atom kinds) words values := by
  induction parts generalizing tags words with
  | nil =>
    cases evaluates_nil.mp tagged
    cases evaluates_nil.mp filled
    exact ⟨[], [], many_nil, each_nil⟩
  | cons part parts ih =>
    obtain ⟨tag, tags, one, more, rfl⟩ := evaluates_cons.mp tagged
    obtain ⟨first, rest, payload, others, rfl⟩ := evaluates_append.mp filled
    obtain ⟨kind, value, kindReads, valueReads⟩ :=
      good part (List.mem_cons_self ..) tag first one payload
    obtain ⟨kinds, values, kindsRead, valuesRead⟩ :=
      ih (fun part inside => good part (List.mem_cons_of_mem _ inside)) more others
    exact ⟨kind :: kinds, value :: values, many_cons kindReads kindsRead,
      each_cons valueReads valuesRead⟩

theorem cell_reads (modulus : ctx.modulus = Field.modulus) {parts : List Part}
    (good : ∀ part ∈ parts, part.Reads ctx env) (small : parts.length < 2 ^ 32) :
    ReadsAs ctx env cell
      (.native parts.length :: parts.map (·.tag) ++ parts.flatMap (·.payload)) := by
  intro words evaluated
  obtain ⟨_, rest, counted, filled, rfl⟩ := evaluates_append.mp evaluated
  obtain ⟨count, tags, one, tagged, rfl⟩ := evaluates_cons.mp counted
  obtain ⟨rfl, _⟩ := native_eval modulus one
  obtain ⟨kinds, values, kindsRead, valuesRead⟩ := parts_read good tagged filled
  refine ⟨values, fun tail => ?_⟩
  have first := kindsRead (rest ++ tail)
  have second := valuesRead tail
  simp [cell, word, small, List.append_assoc, first, second]

theorem evaluates_one {field : Scalar} {words : List Nat} :
    Evaluates ctx env [field] words ↔ ∃ word, field.eval ctx env = .ok word ∧ words = [word] := by
  simp only [evaluates_cons, evaluates_nil]
  constructor
  · rintro ⟨word, _, one, rfl, rfl⟩
    exact ⟨word, one, rfl⟩
  · rintro ⟨word, one, rfl⟩
    exact ⟨word, [], one, rfl, rfl⟩

private theorem each_length {read : α → Read β} {items : List α} {input rest : List Nat} {values : List β}
    (same : each read items input = some (values, rest)) : values.length = items.length := by
  induction items generalizing input values with
  | nil => cases same; rfl
  | cons item items ih =>
    simp only [each, Option.bind_eq_bind, Option.bind_eq_some_iff] at same
    obtain ⟨_, _, _, more, same⟩ := same
    cases same
    exact congrArg (· + 1) (ih more)

private theorem wordCount_bounds (kind : Alignment) : kind.wordCount = kind.wordBounds.length := by
  cases kind with
  | field => rfl
  | compress => rfl
  | bytes length =>
    cases length with
    | zero => rfl
    | succ rest =>
      rw [Alignment.wordBounds, List.length_cons, List.length_replicate, Alignment.wordCount]
      omega

theorem atom_reads {kind : Alignment} {words : List Nat}
    (read : Reads (each word kind.wordBounds) words words) : Reads (atom kind) words ⟨kind, words⟩ := by
  intro tail
  have enough : ¬(words ++ tail).length < kind.wordCount := by
    rw [wordCount_bounds, ← each_length (read tail), List.length_append]
    omega
  rw [atom, ite_eq_right enough, read tail]
  rfl

private theorem atom_one {kind : Alignment} {bound word : Nat} (bounds : kind.wordBounds = [bound])
    (small : word < bound) : Reads (atom kind) [word] ⟨kind, [word]⟩ := by
  refine atom_reads fun tail => ?_
  simp [bounds, each, LedgerInstruction.word, small]

theorem field_part (modulus : ctx.modulus = Field.modulus) (value : Scalar) :
    Part.Reads ctx env ⟨.native (Field.modulus - 2), [value]⟩ := by
  intro tag words tagged filled
  obtain ⟨rfl, _⟩ := native_eval modulus tagged
  obtain ⟨word, one, rfl⟩ := evaluates_one.mp filled
  exact ⟨.field, _, fun _ => rfl, atom_one rfl (eval_fits modulus value one)⟩

theorem compress_part (modulus : ctx.modulus = Field.modulus) (value : Scalar) :
    Part.Reads ctx env ⟨.native (Field.modulus - 1), [value]⟩ := by
  intro tag words tagged filled
  obtain ⟨rfl, _⟩ := native_eval modulus tagged
  obtain ⟨word, one, rfl⟩ := evaluates_one.mp filled
  exact ⟨.compress, _, fun _ => rfl, atom_one rfl (eval_fits modulus value one)⟩

private theorem width_alignment {width : Nat} (small : width < 2 ^ 32) :
    Reads alignment [width] (.bytes width) := by
  intro tail
  have large : 2 ^ 32 < Field.modulus - 2 := by decide
  simp [alignment, small, show width ≠ Field.modulus - 2 by omega,
    show width ≠ Field.modulus - 1 by omega]

theorem width_part (modulus : ctx.modulus = Field.modulus) {width : Nat} {value : Scalar}
    (fits : ∀ word, value.eval ctx env = .ok word → 0 < width ∧ width ≤ 31 ∧ word < 256 ^ width) :
    Part.Reads ctx env ⟨.native width, [value]⟩ := by
  intro tag words tagged filled
  obtain ⟨rfl, _⟩ := native_eval modulus tagged
  obtain ⟨word, evaluated, rfl⟩ := evaluates_one.mp filled
  obtain ⟨positive, one, small⟩ := fits word evaluated
  refine ⟨.bytes tag, _, width_alignment (by omega), atom_one ?_ small⟩
  obtain ⟨length, rfl⟩ := Nat.exists_eq_add_of_lt positive
  simp only [Nat.zero_add, Alignment.wordBounds]
  rw [Nat.mod_eq_of_lt (by omega), Nat.div_eq_of_lt (by omega)]
  rfl

theorem empty_part (modulus : ctx.modulus = Field.modulus) (name : String)
    (value : Expr (.bytes 0)) :
    Part.Reads ctx env ⟨.letE name value (.native 0), []⟩ := by
  intro tag words tagged filled
  cases evaluates_nil.mp filled
  rw [Expr.eval] at tagged
  obtain ⟨_, _, tagged⟩ := bind_ok.mp tagged
  obtain ⟨rfl, _⟩ := native_eval modulus tagged
  exact ⟨.bytes 0, _, width_alignment (by decide), fun _ => rfl⟩

private theorem packed_small (bytes : List Nat) (small : ∀ byte ∈ bytes, byte ≤ 255)
    (start total : Nat) (before : total < 256 ^ start) :
    (bytes.zipIdx start).foldl (fun result item => result + item.1 * 256 ^ item.2) total <
      256 ^ (start + bytes.length) := by
  induction bytes generalizing start total with
  | nil => simpa using before
  | cons byte bytes ih =>
    have bound := small byte (List.mem_cons_self ..)
    have next : total + byte * 256 ^ start < 256 ^ (start + 1) := by
      have scaled := Nat.mul_le_mul_right (256 ^ start) bound
      rw [Nat.pow_succ]
      omega
    have rest := ih (fun byte inside => small byte (List.mem_cons_of_mem _ inside))
      (start + 1) _ next
    simpa [List.zipIdx_cons, Nat.add_assoc, Nat.add_comm 1] using rest

private theorem chunk_small {length index word : Nat} {values : List Nat}
    (small : ∀ byte ∈ values, byte ≤ 255)
    (packed : (Id.run do
      let chunks := (length + 30) / 31
      let rawIndex := chunks - 1 - index
      let start := rawIndex * 31
      let size := min 31 (length - start)
      let part := values.drop start |>.take size
      let mut result := 0
      for (value, index) in part.zipIdx do
        result := result + value * 256 ^ index
      return result) = word) :
    word < 256 ^ min 31 (length - ((length + 30) / 31 - 1 - index) * 31) := by
  subst packed
  simp only [List.forIn_pure_yield_eq_foldl, Id.run_bind, Id.run_pure]
  refine Nat.lt_of_lt_of_le (packed_small _ ?_ 0 0 (by simp)) (Nat.pow_le_pow_right (by decide) ?_)
  · intro byte inside
    exact small byte (List.mem_of_mem_drop (List.mem_of_mem_take inside))
  · simp only [List.length_take, Nat.zero_add]
    exact Nat.min_le_left ..

theorem chunk_eval (modulus : ctx.modulus = Field.modulus) {length index word : Nat}
    {value : Expr (.bytes length)}
    (evaluated : (Expr.bytesField value index).eval ctx env = .ok word) :
    word < 256 ^ min 31 (length - ((length + 30) / 31 - 1 - index) * 31) := by
  rw [Expr.eval] at evaluated
  obtain ⟨values, inner, evaluated⟩ := bind_ok.mp evaluated
  dsimp only at evaluated
  split at evaluated
  · exact chunk_small (eval_fits modulus value inner).2 (Except.ok.inj evaluated)
  · cases evaluated

private theorem chunk_words (modulus : ctx.modulus = Field.modulus) {length : Nat}
    (value : Expr (.bytes length)) (start : Nat) (bounds : List Nat)
    (fits : ∀ offset bound, bounds[offset]? = some bound →
      256 ^ min 31 (length - ((length + 30) / 31 - 1 - (start + offset)) * 31) ≤ bound)
    {words : List Nat}
    (filled : Evaluates ctx env ((List.range' start bounds.length).map (.bytesField value)) words) :
    Reads (each word bounds) words words := by
  induction bounds generalizing start words with
  | nil =>
    cases evaluates_nil.mp filled
    exact each_nil
  | cons bound bounds ih =>
    simp only [List.length_cons, List.range'_succ, List.map_cons] at filled
    obtain ⟨first, rest, one, more, rfl⟩ := evaluates_cons.mp filled
    refine each_cons (first := [first]) (word_reads ?_) (ih (start + 1) ?_ more)
    · exact Nat.lt_of_lt_of_le (chunk_eval modulus one) (by simpa using fits 0 bound rfl)
    · intro offset other found
      simpa [Nat.add_assoc, Nat.add_comm 1] using fits (offset + 1) other (by simpa using found)

theorem bytes_part (modulus : ctx.modulus = Field.modulus) {length : Nat} (small : length < 2 ^ 32)
    (value : Expr (.bytes length)) :
    Part.Reads ctx env ⟨.native length,
      (List.range ((length + 30) / 31)).map (.bytesField value)⟩ := by
  intro tag words tagged filled
  obtain ⟨rfl, _⟩ := native_eval modulus tagged
  refine ⟨.bytes tag, ⟨.bytes tag, words⟩, width_alignment small, atom_reads ?_⟩
  have count : (tag + 30) / 31 = (Alignment.bytes tag).wordBounds.length := wordCount_bounds (.bytes tag)
  rw [count, List.range_eq_range'] at filled
  refine chunk_words modulus value 0 _ ?_ filled
  intro offset bound found
  cases tag with
  | zero => simp [Alignment.wordBounds] at found
  | succ rest =>
    cases offset with
    | zero =>
      cases (Option.some.inj found : 256 ^ (rest % 31 + 1) = bound)
      exact Nat.pow_le_pow_right (by decide) (by omega)
    | succ offset =>
      have same : bound = 256 ^ 31 := List.eq_of_mem_replicate (List.mem_of_getElem? found)
      rw [same]
      exact Nat.pow_le_pow_right (by decide) (Nat.min_le_left ..)

private theorem limbs_small {modulus radix high shifted : Nat} (below : shifted < modulus)
    (split : modulus ≤ radix * high) : shifted / radix < high := by
  exact Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_le below split)

private theorem field_limbs {kind : Foreign.Kind} {value low high modulus : Nat}
    {fields : List Nat} (known : kind.modulus? = some modulus)
    (lowFits : kind.lowRadix ≤ 256 ^ low) (highFits : modulus ≤ kind.lowRadix * 256 ^ high)
    (encoded : Foreign.encodeField kind value = .ok fields) :
    ∃ first second, fields = [first, second] ∧ first < 256 ^ low ∧ second < 256 ^ high := by
  simp only [Foreign.encodeField, known] at encoded
  split at encoded
  · next bound =>
    cases Except.ok.inj encoded
    have radix : 0 < kind.lowRadix := by
      rcases kind with c | c | c <;> cases c <;> decide
    refine ⟨_, _, rfl, Nat.lt_of_lt_of_le (Nat.mod_lt _ radix) lowFits, ?_⟩
    exact limbs_small (Nat.mod_lt _ (by omega)) highFits
  · cases encoded

def Limbs (kind : Foreign.Kind) (fields : List Nat) : Prop :=
  ∀ (index width word : Nat), kind.fieldWidths[index]? = some (some width) → fields[index]? = some word →
    word < 256 ^ width

private theorem two_limbs {kind : Foreign.Kind} {low high : Nat} {fields : List Nat}
    (widths : kind.fieldWidths = [some low, some high])
    (encoded : ∃ first second, fields = [first, second] ∧ first < 256 ^ low ∧ second < 256 ^ high) :
    Limbs kind fields := by
  obtain ⟨first, second, rfl, one, two⟩ := encoded
  intro index width word wide found
  rw [widths] at wide
  match index with
  | 0 => cases wide; cases found; exact one
  | 1 => cases wide; cases found; exact two
  | _ + 2 => cases wide

private theorem point_limbs {curve : Foreign.Curve} {a b c d : Nat} {rest fields : List Nat}
    (same : fields = [a, b, c, d] ++ rest)
    (first : a < 256 ^ 24) (second : b < 256 ^ 8) (third : c < 256 ^ 24) (fourth : d < 256 ^ 8) :
    Limbs (.point curve) fields := by
  subst same
  intro index width word wide found
  match index with
  | 0 => cases curve <;> cases wide <;> cases found <;> exact first
  | 1 => cases curve <;> cases wide <;> cases found <;> exact second
  | 2 => cases curve <;> cases wide <;> cases found <;> exact third
  | 3 => cases curve <;> cases wide <;> cases found <;> exact fourth
  | 4 => cases curve <;> cases wide
  | _ + 5 => cases curve <;> cases wide

theorem limbs_fit {kind : Foreign.Kind} {value : kind.Denote} {fields : List Nat}
    (encoded : Foreign.encodeValue kind value = .ok fields) : Limbs kind fields := by
  rcases kind with curve | curve | curve
  · simp only [Foreign.encodeValue] at encoded
    split at encoded
    · cases curve <;> exact two_limbs rfl (field_limbs rfl (by decide) (by decide) encoded)
    · cases encoded
  · simp only [Foreign.encodeValue] at encoded
    split at encoded
    · cases curve <;> exact two_limbs rfl (field_limbs rfl (by decide) (by decide) encoded)
    · cases encoded
  · simp only [Foreign.encodeValue, Foreign.encodePoint] at encoded
    split at encoded
    · cases value with
      | identity =>
        cases Except.ok.inj encoded
        cases curve <;> exact point_limbs rfl (by decide) (by decide) (by decide) (by decide)
      | affine x y =>
        obtain ⟨xs, one, encoded⟩ := bind_ok.mp encoded
        obtain ⟨ys, two, encoded⟩ := bind_ok.mp encoded
        cases curve <;> cases Except.ok.inj encoded
        all_goals
          obtain ⟨a, b, rfl, first, second⟩ := field_limbs (low := 24) (high := 8) rfl (by decide) (by decide) one
          obtain ⟨c, d, rfl, third, fourth⟩ := field_limbs (low := 24) (high := 8) rfl (by decide) (by decide) two
          exact point_limbs rfl first second third fourth
    · cases encoded

end Noctium.Verification.LedgerInstructionCells
