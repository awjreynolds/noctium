import Noctium.Verification.ReuseRuns
import Noctium.Verification.ScalarImmediate

/-! Byte packing. The lowerer skips literal zero bytes and scales once over a
run of them. The packed field still has the little-endian value of every byte. -/
namespace Noctium.Verification.ReusePacking

open Lean Noctium.Backend Zkir ReuseSemantics ReuseCache ReuseKeys ReuseTrace ReuseHelpers
  ReuseRuns

open_lowering scalePackedBytes packBytesRecAux packBytesRec packBytes

/-- The two operations packing emits, on canonical field values. -/
structure Arithmetic (evaluate : Evaluator) : Prop where
  add : ∀ x y, x < Field.modulus → y < Field.modulus →
    evaluate {op := some (.str "add")} {a := some [.native x], b := some [.native y]} =
      some [.native ((x + y) % Field.modulus)]
  mul : ∀ x y, x < Field.modulus → y < Field.modulus →
    evaluate {op := some (.str "mul")} {a := some [.native x], b := some [.native y]} =
      some [.native (x * y % Field.modulus)]

theorem read_single (assignment : Values) (text : String) :
    readTexts assignment [text] = (readText assignment text).map fun value => [value] := by
  unfold readTexts
  rw [List.mapM_cons]
  cases readText assignment text <;> rfl

theorem read_cons {assignment : Values} {text : String} {rest : List String}
    {values : List Value} :
    readTexts assignment (text :: rest) = some values ↔ ∃ first others, values = first :: others ∧
      readText assignment text = some first ∧ readTexts assignment rest = some others := by
  unfold readTexts
  rw [List.mapM_cons]
  cases readText assignment text <;> cases List.mapM (readText assignment) rest <;>
    simp [eq_comm]

theorem read_length {assignment : Values} : ∀ {names : List String} {values : List Value},
    readTexts assignment names = some values → values.length = names.length
  | [], _, given => by cases given; rfl
  | _ :: _, _, given => by
    obtain ⟨_, _, rfl, _, held⟩ := read_cons.mp given
    exact congrArg (· + 1) (read_length held)

theorem read_immediate (assignment : Values) {number : Nat} (canonical : number < Field.modulus) :
    readText assignment (fieldImmediate number) = some (.native number) := by
  have isHex : (fieldImmediate number).startsWith "0x" = true := by
    simp [fieldImmediate]
  simp only [readText, isHex, ite_true,
    ScalarImmediate.decode_fieldImmediate_exact number canonical]
  simp [Except.toOption, NativeRelation.scalar, Nat.mod_eq_of_lt canonical]

theorem read_zero (assignment : Values) : readText assignment "0x00" = some (.native 0) :=
  read_immediate assignment (number := 0) (by decide)

theorem ordinary_instruction {op : String} {fields : List (String × Json)}
    (plain : ∀ entry ∈ fields, entry.1 ≠ "op") (other : op ≠ "noctium_invalid_lowering") :
    Ordinary (instruction op fields) := by
  have found : opcode (instruction op fields) = some op := by
    unfold opcode instruction
    rw [field_mkObj, List.reverse_cons, List.findSome?_append,
      List.findSome?_eq_none_iff.mpr fun entry member => by
        simp [plain entry (List.mem_reverse.mp member)]]
    rfl
  unfold Ordinary
  rw [found]
  simpa using other

section Rules

variable {evaluate : Evaluator} {layout : String → Json}

theorem runs_binary (rules : Arithmetic evaluate) {left right : String} {x y : Nat}
    (small : x < Field.modulus) (little : y < Field.modulus) :
    Runs evaluate layout [left, right] [.native x, .native y] (binary "add" left right)
        [.native ((x + y) % Field.modulus)] (fun _ => True) ∧
      Runs evaluate layout [left, right] [.native x, .native y] (binary "mul" left right)
        [.native (x * y % Field.modulus)] fun _ => True := by
  have gives : ∀ (op : String) (value : Nat) (assignment : Values) (out : String),
      evaluate {op := some (.str op)} {a := some [.native x], b := some [.native y]} =
        some [.native value] →
      readTexts assignment [left, right] = some [.native x, .native y] →
      evaluate (parameters (instruction op [("a", toJson left), ("b", toJson right),
          ("output", toJson out)]))
        (operands assignment (instruction op [("a", toJson left), ("b", toJson right),
          ("output", toJson out)])) = some [.native value] := by
    intro op value assignment out rule given
    obtain ⟨_, _, same, first, rest⟩ := read_cons.mp given
    cases same
    obtain ⟨_, _, same, second, _⟩ := read_cons.mp rest
    cases same
    rw [← rule]
    congr 1 <;>
      simp [operands, readField, instruction, field_mkObj, texts_string, read_single,
        first, second] <;> rfl
  exact ⟨runs_row (keeps_binary "add" left right (by simp)) (single_key (stem := "add") (by show family "add" = _; decide) (by decide))
      (fun out => binary_row layout left right out "add" (by simp))
      (fun assignment out given => gives "add" _ assignment out (rules.add x y small little) given)
      (fun _ => ordinary_instruction (by simp) (by decide))
      fun _ => instruction_real _ _,
    runs_row (keeps_binary "mul" left right (by simp)) (single_key (stem := "mul") (by show family "mul" = _; decide) (by decide))
      (fun out => binary_row layout left right out "mul" (by simp))
      (fun assignment out given => gives "mul" _ assignment out (rules.mul x y small little) given)
      (fun _ => ordinary_instruction (by simp) (by decide))
      fun _ => instruction_real _ _⟩

private theorem modulus_pos : 0 < Field.modulus := by decide

private theorem reduced (number : Nat) : number % Field.modulus < Field.modulus :=
  Nat.mod_lt _ modulus_pos

/-- Scaling skips a zero run of length zero and the literal zero. -/
theorem runs_scale (rules : Arithmetic evaluate) (zeros : Nat) (text : String) {x : Nat}
    (small : x < Field.modulus) :
    Runs evaluate layout [text] [.native x] (scalePackedBytes zeros text)
      [.native (256 ^ zeros * x % Field.modulus)] fun _ => True := by
  unfold scalePackedBytes
  split
  · next skip =>
    refine Runs.pure trivial (fun _ member => .inl member) fun assignment given => ?_
    show readTexts assignment [text] = _
    rw [given]
    simp only [Bool.or_eq_true, beq_iff_eq] at skip
    rcases skip with rfl | rfl
    · simp [Nat.mod_eq_of_lt small]
    · rw [read_single, read_zero] at given
      cases given
      rfl
  · refine Runs.restate (Runs.focus (runs_binary rules (reduced (256 ^ zeros)) small).2
      ?_ fun assignment given => ?_) fun _ _ => ?_
    · intro found member
      rcases List.mem_cons.mp member with rfl | rest
      · exact .inr fun next => Below.immediate next _
      · exact .inl rest
    · have canonical : 256 ^ zeros % nativeModulus < Field.modulus := reduced _
      exact read_cons.mpr ⟨_, _, rfl, read_immediate assignment canonical, given⟩
    · simp [Nat.mod_mul_mod]

private theorem joined {test : Prop} [Decidable test] (short : StateM LowerState α)
    (first : StateM LowerState γ) (second : γ → StateM LowerState α)
    (next : α → StateM LowerState β) :
    (if test then short >>= next else first >>= fun found => second found >>= next) =
      (if test then short else first >>= second) >>= next := by
  split <;> simp

/-- One pass packs `256 ^ zeros` times the little-endian value. -/
theorem runs_packBytesRecAux (rules : Arithmetic evaluate) :
    ∀ (bytes : List String) (zeros : Nat) (xs : List Nat), bytes.length = xs.length →
      (∀ x ∈ xs, x < 256) →
      Runs evaluate layout bytes (xs.map .native) (packBytesRecAux zeros bytes)
        [.native (256 ^ zeros * Native.littleEndian xs % Field.modulus)] fun _ => True
  | [], zeros, [], _, _ => by
    rw [packBytesRecAux]
    refine Runs.pure trivial (fun text member => .inr fun next => ?_) fun assignment given => ?_
    · rw [List.mem_singleton.mp member]
      exact Below.immediate next 0
    · simp [Texts.texts, read_single, read_zero, Native.littleEndian]
  | byte :: rest, zeros, x :: xs, length, small => by
    have low : x < 256 := small x (by simp)
    have canonical : x < Field.modulus := Nat.lt_trans low (by decide)
    have others : ∀ x ∈ xs, x < 256 := fun x member => small x (List.mem_cons_of_mem _ member)
    have shorter : rest.length = xs.length := by simpa using length
    have tail : ∀ zeros, Runs evaluate layout (byte :: rest) ((x :: xs).map .native)
        (packBytesRecAux zeros rest)
        [.native (256 ^ zeros * Native.littleEndian xs % Field.modulus)] fun _ => True :=
      fun zeros => (runs_packBytesRecAux rules rest zeros xs shorter others).focus
        (fun _ member => .inl (List.mem_cons_of_mem _ member)) fun assignment given => by
          obtain ⟨_, _, same, _, held⟩ := read_cons.mp given
          cases same
          exact held
    rw [packBytesRecAux]
    split
    · next zero =>
      refine (tail (zeros + 1)).restate fun assignment given => ?_
      obtain ⟨_, _, same, held, _⟩ := read_cons.mp given
      cases same
      rw [beq_iff_eq.mp zero, read_zero] at held
      cases held
      simp [Native.littleEndian, Nat.pow_succ, Nat.mul_assoc]
    · refine Runs.bind (tail 0) fun suffix _ => ?_
      dsimp only
      rw [joined]
      refine Runs.bind (middle := [.native ((x + 256 * Native.littleEndian xs) % Field.modulus)])
        (α := String) (fact := fun _ => True) ?_ fun packed _ => ?_
      · simp only [Nat.pow_zero, Nat.one_mul]
        split
        · next none =>
          refine Runs.pure trivial (fun _ member => .inl ?_) fun assignment given => ?_
          · rw [List.mem_singleton.mp member]
            simp [Texts.texts]
          · obtain ⟨_, _, same, first, held⟩ := read_cons.mp given
            cases same
            rw [beq_iff_eq.mp none, read_zero] at first
            injection first with first
            injection first with first
            obtain ⟨_, _, same, second, _⟩ := read_cons.mp held
            cases same
            show readTexts assignment [byte] = _
            rw [read_single, second, Nat.add_mod, Nat.mul_mod, ← first]
            simp [Nat.mod_eq_of_lt canonical]
        · refine Runs.bind (middle := [.native
            (256 * (Native.littleEndian xs % Field.modulus) % Field.modulus)])
            (α := String) (fact := fun _ => True) ?_ fun scaled _ => ?_
          · refine (runs_binary rules (by decide) (reduced _)).2.focus ?_ fun assignment given => ?_
            · intro text member
              rcases List.mem_cons.mp member with rfl | rest
              · exact .inr fun next => Below.immediate next 256
              · exact .inl (List.mem_append_left _ rest)
            · obtain ⟨_, _, same, first, _⟩ := read_cons.mp given
              cases same
              exact read_cons.mpr ⟨_, _, rfl,
                read_immediate assignment (number := 256) (by decide), by rw [read_single, first]; rfl⟩
          · refine ((runs_binary rules canonical
              (reduced (256 * (Native.littleEndian xs % Field.modulus)))).1.focus ?_
              fun assignment given => ?_).restate fun _ _ => ?_
            · intro text member
              rcases List.mem_cons.mp member with rfl | rest
              · exact .inl (by simp)
              · rw [List.mem_singleton.mp rest]
                exact .inl (by simp [Texts.texts])
            · obtain ⟨_, _, same, first, held⟩ := read_cons.mp given
              cases same
              obtain ⟨_, _, same, _, held⟩ := read_cons.mp held
              cases same
              obtain ⟨_, _, same, second, _⟩ := read_cons.mp held
              cases same
              exact read_cons.mpr ⟨_, _, rfl, second, by rw [read_single, first]; rfl⟩
            · simp [Nat.add_mod, Nat.mul_mod]
      · refine ((runs_scale rules zeros packed
            (reduced (x + 256 * Native.littleEndian xs))).focus
          (fun _ member => .inl (List.mem_append_left _ member)) ?_).restate fun _ _ => ?_
        · intro assignment given
          obtain ⟨_, _, same, first, _⟩ := read_cons.mp given
          cases same
          rw [read_single, first]
          rfl
        · simp [Native.littleEndian, Nat.mul_mod]

private theorem zeros_value {assignment : Values} : ∀ {bytes : List String} {xs : List Nat},
    bytes.all (fun byte => byte == "0x00") = true →
    readTexts assignment bytes = some (xs.map .native) → Native.littleEndian xs = 0
  | _, [], _, _ => rfl
  | [], _ :: _, _, given => by cases given
  | byte :: rest, x :: xs, all, given => by
    rw [List.all_cons, Bool.and_eq_true, beq_iff_eq] at all
    obtain ⟨_, _, same, first, held⟩ := read_cons.mp given
    cases same
    rw [all.1, read_zero] at first
    cases first
    simp [Native.littleEndian, zeros_value all.2 held]

/-- Packing at most 31 bytes gives their little-endian value. -/
theorem runs_packBytes (rules : Arithmetic evaluate) {bytes : List String} {xs : List Nat}
    (length : bytes.length = xs.length) (small : ∀ x ∈ xs, x < 256) (fits : xs.length ≤ 31) :
    Runs evaluate layout bytes (xs.map .native) (packBytes bytes)
      [.native (Native.littleEndian xs)] fun _ => True := by
  have bound : Native.littleEndian xs < Field.modulus :=
    Nat.lt_of_lt_of_le (ScalarTermMeaning.littleEndian_lt_pow_of_bytes xs small)
      (Nat.le_trans (Nat.pow_le_pow_right (by decide) fits) (by decide))
  unfold packBytes packBytesRec
  split
  · next zero =>
    refine Runs.pure trivial (fun text member => .inr fun next => ?_) fun assignment given => ?_
    · rw [List.mem_singleton.mp member]
      exact Below.immediate next 0
    · rw [zeros_value zero given]
      simp [Texts.texts, read_single, read_zero]
  · have run := runs_packBytesRecAux (layout := layout) rules bytes 0 xs length small
    simpa [Nat.mod_eq_of_lt bound] using run

/-- Packing keeps the accepted executions. Under `assignment` the names of up to
31 bytes read `xs`, some of them possibly literal zeros. Every accepted
execution of the emitted rows gives the packed field the little-endian value of
all of `xs`, and every accepted start extends to one. So whether a zero is a
literal, which decides the rows, never changes the field. -/
theorem packBytes_exact (rules : Arithmetic evaluate) {bytes : List String} {xs : List Nat}
    {state : LowerState} (traced : Traced layout state) (clean : ¬ Rejected state)
    (below : ∀ text ∈ bytes, Below state.next text) (small : ∀ x ∈ xs, x < 256)
    (fits : xs.length ≤ 31) :
    (∀ assignment, Accepts evaluate assignment
        ((packBytes bytes).run state).2.instructions.toList →
      readTexts assignment bytes = some (xs.map .native) →
      readText assignment ((packBytes bytes).run state).1 =
        some (.native (Native.littleEndian xs))) ∧
    ∀ assignment, Accepts evaluate assignment state.instructions.toList →
      readTexts assignment bytes = some (xs.map .native) → ∃ extended,
        Extends state.next assignment extended ∧ Accepts evaluate extended
          ((packBytes bytes).run state).2.instructions.toList := by
  have width : ∀ {assignment : Values}, readTexts assignment bytes = some (xs.map .native) →
      bytes.length = xs.length := fun given => by
    simpa using (read_length given).symm
  have run := fun length =>
    runs_packBytes (layout := layout) rules (bytes := bytes) length small fits state traced clean
      below
  constructor
  · intro assignment accepted given
    have result := (run (width given)).sound assignment accepted given
    obtain ⟨_, _, same, first, _⟩ := read_cons.mp result
    cases same
    exact first
  · exact fun assignment accepted given => (run (width given)).complete assignment accepted given

end Rules

end Noctium.Verification.ReusePacking
