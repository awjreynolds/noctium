import Noctium.Verification.ReuseCoordinates
import Noctium.Verification.ReuseLeaves
import Noctium.Verification.ReuseMatched
import Noctium.Verification.ReuseShipped
import Noctium.Verification.ReuseSites

/-! An executable evaluator that meets every premise of the reuse theorems. It
follows the pinned ZKIR 4 executor row by row for field, byte, Boolean and
checking rows. Curve and hash rows are not modelled, because no reuse theorem
assumes anything about them. `scripts/proofs/replay-reuse-evaluator.sh` compares
it with that executor on generated programs. That is a test and not a proof. -/
namespace Noctium.Verification.ReuseEvaluator

open Lean Noctium.Backend ReuseSemantics ReuseLeaves

/-- The longest fixed byte string the executor accepts. -/
def maxBytes : Nat := 2 ^ 24

/-- The little-endian digits of a number, in base 256. -/
def digits : Nat → Nat → List Nat
  | 0, _ => []
  | count + 1, value => value % 256 :: digits count (value / 256)

/-- Decode a string of `length` bytes from chunks of 31. -/
def unpack : Nat → List Value → Option (List Nat)
  | length, [] => if length = 0 then some [] else none
  | length, .native value :: rest =>
    if length = 0 ∨ 256 ^ min 31 length ≤ value then none
    else (unpack (length - 31) rest).map (digits (min 31 length) value ++ ·)
  | _, _ => none

def constant (value : Option Json) : Nat :=
  match value with
  | some value => value.getNat?.toOption.getD 0
  | none => 0

/-- The native types two operands must share to be constrained equal or selected. -/
def sameType : Value → Value → _root_.Bool
  | .native _, .native _ | .bool _, .bool _ | .jubjubScalar _, .jubjubScalar _
  | .jubjubPoint _ _, .jubjubPoint _ _ => true
  | .uint 255 _, .uint 255 _ => true
  | .bytes left _, .bytes right _ => left == right
  | _, _ => false

/-- The operands `test_eq` compares. Byte strings of different lengths are unequal. -/
def comparable : Value → Value → _root_.Bool
  | .bytes _ _, .bytes _ _ => true
  | x, y => sameType x y

/-- The operands `cond_select` chooses between. The executor stops when their
types differ, so it accepts any value against itself. -/
def selectable (x y : Value) : _root_.Bool := sameType x y || decide (x = y)

/-- A native zero or one. -/
def bit : Value → Option _root_.Bool
  | .native 0 => some false
  | .native 1 => some true
  | _ => none

def isNative : Value → _root_.Bool
  | .native _ => true
  | _ => false

def encodeValue : Value → Option (List Value)
  | .native value => some [.native value]
  | .bool value => some [.native value.toNat]
  | .uint 255 value => some [.native value]
  | .bytes _ values => some (chunkValues values)
  | .jubjubScalar value => some [.native value]
  | _ => none

private def bools (values : List Value) : Option (List _root_.Bool) :=
  if values.isEmpty then none else values.mapM fun
    | .bool value => some value
    | _ => none

/-- Arithmetic, selection and typed copies. -/
def arithmeticRow (op : String) (row : Parameters) (values : Operands) : Option (List Value) :=
  match op, values with
  | "add", {a := some [.native x], b := some [.native y], ..} =>
    some [.native ((x + y) % Field.modulus)]
  | "mul", {a := some [.native x], b := some [.native y], ..} =>
    some [.native (x * y % Field.modulus)]
  | "neg", {a := some [.native x], ..} => some [.native ((Field.modulus - x) % Field.modulus)]
  | "neg", {a := some [.bool x], ..} => some [.bool !x]
  | "not", {a := some [value], ..} => (bit value).map fun set => [.native (!set).toNat]
  | "and", {inputs := some items, ..} => (bools items).map fun items => [.bool (items.all id)]
  | "or", {inputs := some items, ..} => (bools items).map fun items => [.bool (items.any id)]
  | "xor", {inputs := some items, ..} =>
    (bools items).map fun items => [.bool (items.foldl (· ^^ ·) false)]
  | "test_eq", {a := some [x], b := some [y], ..} =>
    if comparable x y then some [.native (x == y).toNat] else none
  | "cond_select", {bit := some [chosen], a := some [x], b := some [y], ..} =>
    if selectable x y then (bit chosen).map fun set => [if set then x else y] else none
  | "copy", {val := some [value], ..} => some [value]
  | "less_than", {a := some [.native x], b := some [.native y], ..} =>
    let limit := 2 ^ constant row.bits
    if constant row.bits < 255 ∧ x < limit ∧ y < limit then
      some [.native (decide (x < y)).toNat] else none
  | "jubjub_scalar_from_native", {native := some [.native x], ..} =>
    some [.jubjubScalar (x % Jubjub.scalarOrder)]
  | "load_constant", _ =>
    match row.type, (row.encoding.bind texts).bind (readTexts fun _ => .bool false) with
    | some (.str "Bool"), some [value] => (bit value).map fun set => [.bool set]
    | some (.str "Scalar<BLS12-381>"), some [.native value] => some [.native value]
    | _, _ => none
  | _, _ => none

/-- Fixed byte strings and their field encodings. -/
def bytesRow (op : String) (row : Parameters) (values : Operands) : Option (List Value) :=
  match op, values with
  | "encode", {input := some [value], ..} => encodeValue value
  | "bytes_from_natives", {inputs := some chunks, ..} =>
    let length := constant row.len
    if 0 < length ∧ length ≤ maxBytes then
      (unpack length chunks).map fun bytes => [.bytes length bytes] else none
  | "bytes_into_natives", {bytes := some [.bytes _ xs], ..} => some (chunkValues xs)
  | "slice", {bytes := some [.bytes _ xs], ..} =>
    let start := constant row.start
    let length := constant row.len
    if 0 < length ∧ start + length ≤ xs.length then
      some [.bytes length ((xs.drop start).take length)] else none
  | "concat", {inputs := some [.bytes n xs, .bytes m ys], ..} =>
    if 0 < n + m ∧ n + m ≤ maxBytes then some [.bytes (n + m) (xs ++ ys)] else none
  | "reverse", {bytes := some [.bytes n xs], ..} => some [.bytes n xs.reverse]
  | "nth", {bytes := some [.bytes _ xs], ..} =>
    match xs[constant row.index]? with
    | some x => if x < 256 then some [.uint 255 x] else none
    | none => none
  | "to_bytes", {input := some [.native x], ..} => some [.bytes 32 (digits 32 x)]
  | "to_bytes", {input := some [.jubjubScalar x], ..} => some [.bytes 32 (digits 32 x)]
  | "from_bytes", {bytes := some [.bytes _ xs], ..} =>
    match row.type with
    | some (.str "Scalar<BLS12-381>") =>
      some [.native (Native.littleEndian xs % Field.modulus)]
    | some (.str "Scalar<Jubjub>") =>
      some [.jubjubScalar (Native.littleEndian xs % Jubjub.scalarOrder)]
    | _ => none
  | _, _ => none

/-- Rows that only accept or reject. -/
def checkRow (op : String) (row : Parameters) (values : Operands) : Option (List Value) :=
  match op, values with
  | "constrain_eq", {a := some [x], b := some [y], ..} =>
    if sameType x y ∧ x = y then some [] else none
  | "constrain_bits", {val := some [.native x], ..} =>
    if constant row.bits < 255 ∧ x < 2 ^ constant row.bits then some [] else none
  | "constrain_to_boolean", {val := some [value], ..} => (bit value).map fun _ => []
  | "assert", {cond := some [.native 1], ..} => some []
  | "impact", {guard := some [guarded], inputs := some shown, ..} =>
    match bit guarded with
    | some true => if shown.all isNative then some [] else none
    | some false => some []
    | none => none
  | "output", {vals := some _, ..} => some []
  | _, _ => none

/-- The pinned executor on the rows modelled here. It fails on any other row. -/
def nativeRows : Evaluator := fun row values =>
  match row.op with
  | some (.str op) =>
    arithmeticRow op row values <|> bytesRow op row values <|> checkRow op row values
  | _ => none

private theorem constant_toJson (value : Nat) : constant (some (toJson value)) = value := rfl

private theorem digits_zero : ∀ count, digits count 0 = List.replicate count 0
  | 0 => rfl
  | count + 1 => by simp [digits, digits_zero count, List.replicate_succ]

private theorem digits_littleEndian : ∀ (xs : List Nat) (extra : Nat), (∀ x ∈ xs, x < 256) →
    digits (xs.length + extra) (Native.littleEndian xs) = xs ++ List.replicate extra 0
  | [], extra, _ => by simpa [Native.littleEndian] using digits_zero extra
  | x :: xs, extra, small => by
    have low : x < 256 := small x (by simp)
    have rest := digits_littleEndian xs extra fun y member =>
      small y (List.mem_cons_of_mem _ member)
    rw [List.length_cons, Nat.add_right_comm]
    simp only [digits, Native.littleEndian, List.cons_append]
    rw [show (x + 256 * Native.littleEndian xs) % 256 = x by omega,
      show (x + 256 * Native.littleEndian xs) / 256 = Native.littleEndian xs by omega, rest]

private theorem littleEndian_bound : ∀ (xs : List Nat), (∀ x ∈ xs, x < 256) →
    Native.littleEndian xs < 256 ^ xs.length
  | [], _ => by simp [Native.littleEndian]
  | x :: xs, small => by
    have low : x < 256 := small x (by simp)
    have rest := littleEndian_bound xs fun y member => small y (List.mem_cons_of_mem _ member)
    simp only [Native.littleEndian, List.length_cons, Nat.pow_succ]
    omega

private theorem chunks_step {xs : List Nat} (some_ : 0 < xs.length) :
    chunkValues xs =
      .native (Native.littleEndian (xs.take 31)) :: chunkValues (xs.drop 31) := by
  have more : bytesChunkCount xs.length = bytesChunkCount (xs.drop 31).length + 1 := by
    unfold bytesChunkCount
    simp only [List.length_drop]
    omega
  unfold chunkValues
  rw [more, List.range_succ_eq_map, List.map_cons, List.map_map]
  congr 1
  refine List.map_congr_left fun index _ => ?_
  simp [List.drop_drop, Nat.succ_mul, Nat.add_comm]

private theorem unpack_chunks (xs : List Nat) (small : ∀ x ∈ xs, x < 256) :
    unpack xs.length (chunkValues xs) = some xs := by
  by_cases some_ : 0 < xs.length
  · have first := fun x (member : x ∈ xs.take 31) => small x (List.mem_of_mem_take member)
    have part := digits_littleEndian (xs.take 31) 0 first
    have bound := littleEndian_bound (xs.take 31) first
    have rest := unpack_chunks (xs.drop 31) fun x member => small x (List.mem_of_mem_drop member)
    have width : (xs.take 31).length = min 31 xs.length := List.length_take
    rw [List.length_drop] at rest
    rw [Nat.add_zero, width, List.replicate_zero, List.append_nil] at part
    rw [width] at bound
    rw [chunks_step some_, unpack, ite_eq_right (by omega), rest, part, Option.map_some,
      List.take_append_drop]
  · rw [List.eq_nil_of_length_eq_zero (by omega : xs.length = 0)]
    rfl
termination_by xs.length
decreasing_by simp only [List.length_drop]; omega

theorem nativeRows_bytes : ByteRows nativeRows maxBytes where
  add _ _ _ _ := rfl
  mul _ _ _ _ := rfl
  fromNatives xs some_ fits small := by
    simp [nativeRows, arithmeticRow, bytesRow, constant_toJson, some_, fits,
      unpack_chunks xs small]
  intoNatives _ _ _ _ := rfl
  slice xs start count some_ inside _ _ := by
    simp [nativeRows, arithmeticRow, bytesRow, constant_toJson, some_, inside]
  concat xs ys some_ _ fits _ := by
    have inside : 0 < xs.length + ys.length ∧ xs.length + ys.length ≤ maxBytes := by omega
    simp only [nativeRows, arithmeticRow, bytesRow, ite_eq_left inside]
    rfl
  reverse _ _ _ _ := rfl
  toBytes x small := by
    have low := digits_littleEndian [x] 31 (by simpa using small)
    simp only [Native.littleEndian, Nat.mul_zero, Nat.add_zero] at low
    exact congrArg (fun bytes => some [Value.bytes 32 bytes]) low
  nth xs index inside _ small := by
    have low := small _ (List.getElem_mem inside)
    simp [nativeRows, arithmeticRow, bytesRow, constant_toJson, List.getElem?_eq_getElem inside,
      low]
  encodeByte _ _ := rfl

theorem nativeRows_equality : ReuseCoordinates.EqualityRule nativeRows := by
  intro left right outs run
  change checkRow "constrain_eq" _ {a := left, b := right} = _ at run
  unfold checkRow at run
  split at run
  case h_1 =>
    split at run
    · next equal => simp_all
    · cases run
  all_goals simp_all

theorem nativeRows_range : ReuseShipped.RangeRule nativeRows := by
  intro value narrow wide _ ordered bound run
  have wider : 2 ^ narrow ≤ 2 ^ wide := Nat.pow_le_pow_right (by decide) ordered
  have limit : wide < 255 := Nat.lt_of_le_of_lt bound (by decide)
  cases value with
  | native x =>
    have shape : ∀ bits : Nat, nativeRows
        {op := some (toJson "constrain_bits"), bits := some (toJson bits)}
        {val := some [.native x]} = if bits < 255 ∧ x < 2 ^ bits then some [] else none :=
      fun _ => rfl
    rw [shape] at run ⊢
    split at run
    · next inside => exact ite_eq_left ⟨limit, Nat.lt_of_lt_of_le inside.2 wider⟩
    · cases run
  | _ => cases run

theorem nativeRows_checks : ReuseBounds.CheckRules nativeRows where
  bits values bits outs narrow run := by
    change checkRow "constrain_bits" _ {val := values} = _ at run
    unfold checkRow at run
    split at run <;> simp_all [constant_toJson]
    grind
  equality := nativeRows_equality
  copy _ _ run := (Option.some.inj run).symm
  select chosen yes no outs run := by
    replace run : (arithmeticRow "cond_select" _
      {bit := chosen, a := some [yes], b := some [no]} <|> none) = some outs := run
    simp only [Option.orElse_eq_orElse, Option.orElse_eq_or, Option.or_none] at run
    unfold arithmeticRow at run
    split at run <;> simp_all
    split at run
    · obtain ⟨set, _, same⟩ := Option.map_eq_some_iff.mp run
      cases set <;> simp_all
    · simp_all
  nth bytes index outs run := by
    replace run : (bytesRow "nth" {op := some (toJson "nth"), index := some (toJson index)}
      {bytes} <|> none) = some outs := run
    simp only [Option.orElse_eq_orElse, Option.orElse_eq_or, Option.or_none] at run
    unfold bytesRow at run
    split at run <;> simp_all
    grind
  encode _ _ _ run := (Option.some.inj run).symm

private theorem digits_bytes : ∀ count value, (digits count value).length = count ∧
    ∀ x ∈ digits count value, x < 256
  | 0, _ => ⟨rfl, fun _ member => nomatch member⟩
  | count + 1, value => by
    obtain ⟨long, small⟩ := digits_bytes count (value / 256)
    refine ⟨congrArg (· + 1) long, fun x member => ?_⟩
    rcases List.mem_cons.mp member with rfl | other
    · exact Nat.mod_lt _ (by decide)
    · exact small x other

/-- `nativeRows` gives no result for a digest, so the first rule asks nothing of it. -/
theorem nativeRows_lengths : ReuseChunks.Lengths nativeRows where
  digest op length alignment inputs outs member run := by
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at member
    rcases member with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> cases run
  convert input outs run := by
    replace run : (bytesRow "to_bytes" {op := some (.str "to_bytes")} {input} <|> none) =
      some outs := run
    simp only [Option.orElse_eq_orElse, Option.orElse_eq_or, Option.or_none] at run
    unfold bytesRow at run
    split at run <;> first
      | cases run
        exact ⟨_, (digits_bytes 32 _).1, (digits_bytes 32 _).2, rfl⟩
      | (next named _ => exact absurd named (by decide))
      | cases run

/-- `nativeRows` meets every rule the packing and leaf theorems use. -/
theorem nativeRows_rules : ReuseSites.Rules nativeRows maxBytes where
  range := nativeRows_range
  bytes := nativeRows_bytes
  checks := nativeRows_checks
  room := by decide

private theorem bit_value {value : Value} {set : _root_.Bool} (read : bit value = some set) :
    value = .native set.toNat := by
  unfold bit at read
  split at read <;> cases read <;> rfl

private theorem native_bit (set : _root_.Bool) :
    [Value.native set.toNat] = [.native 0] ∨ [Value.native set.toNat] = [.native 1] := by
  cases set <;> simp

private theorem stopped {outs : List Value} (run : (none : Option (List Value)) = some outs) :
    False := nomatch run

private theorem gate_bit {inputs : Option (List Value)} {outs : List Value}
    {join : List _root_.Bool → _root_.Bool}
    (run : (inputs.bind bools).map (fun items => [Value.bool (join items)]) = some outs) :
    ∃ set, outs = [.bool set] := by
  obtain ⟨items, _, rfl⟩ := Option.map_eq_some_iff.mp run
  exact ⟨_, rfl⟩

private theorem or_nothing (result : Option (List Value)) : (result <|> none) = result := by
  cases result <;> rfl

/-- `nativeRows` meets every rule the theorems about undoing reuse need. -/
theorem nativeRows_lawful : ReuseTwin.Lawful nativeRows where
  check
    | some [value], outs, run => by
      obtain ⟨set, read, _⟩ := Option.map_eq_some_iff.mp
        (show (bit value).map (fun _ => []) = some outs from run)
      rw [bit_value read]
      cases set <;> simp
    | none, _, run | some [], _, run | some (_ :: _ :: _), _, run => (stopped run).elim
  compare
    | bits, some [x], some [y], outs, run => by
      cases x <;> cases y <;> try exact (stopped run).elim
      rename_i x y
      replace run : ((if bits < 255 ∧ x < 2 ^ bits ∧ y < 2 ^ bits then
        some [.native (decide (x < y)).toNat] else none) <|> none) = some outs := run
      rw [or_nothing] at run
      split at run
      · exact Option.some.inj run ▸ native_bit _
      · exact (stopped run).elim
    | _, none, _, _, run | _, some [], _, _, run => (stopped run).elim
    | _, some [x], none, _, run | _, some [x], some [], _, run
    | _, some (x :: _ :: _), _, _, run => by cases x <;> exact (stopped run).elim
    | _, some [x], some (y :: _ :: _), _, run => by
      cases x <;> cases y <;> exact (stopped run).elim
  test
    | some [x], some [y], outs, run => by
      replace run : ((if comparable x y then some [.native (x == y).toNat] else none) <|> none) =
        some outs := run
      rw [or_nothing] at run
      split at run
      · exact Option.some.inj run ▸ native_bit _
      · exact (stopped run).elim
    | some [_], none, _, run | some [_], some [], _, run | some [_], some (_ :: _ :: _), _, run
    | none, _, _, run | some [], _, _, run | some (_ :: _ :: _), _, _, run => (stopped run).elim
  not
    | some [value], outs, run => by
      replace run : ((bit value).map (fun set => [Value.native (!set).toNat]) <|> none) =
        some outs := run
      rw [or_nothing] at run
      obtain ⟨set, _, rfl⟩ := Option.map_eq_some_iff.mp run
      exact native_bit _
    | none, _, run | some [], _, run | some (_ :: _ :: _), _, run => (stopped run).elim
  copy _ _ run := (Option.some.inj run).symm
  select := nativeRows_checks.select
  gate opcode member inputs outs run := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    cases inputs with
    | none => rcases member with rfl | rfl | rfl <;> exact (stopped run).elim
    | some items =>
      rcases member with rfl | rfl | rfl
      · exact gate_bit (inputs := some items) (join := (·.all id)) ((or_nothing _).symm.trans run)
      · exact gate_bit (inputs := some items) (join := (·.any id)) ((or_nothing _).symm.trans run)
      · exact gate_bit (inputs := some items) (join := (·.foldl (· ^^ ·) false))
          ((or_nothing _).symm.trans run)
  encode _ _ run := (Option.some.inj run).symm
  pick chosen value zeroOne := by
    have same : selectable value value = true := by simp [selectable]
    have shape : nativeRows {op := some (toJson "cond_select")}
        {bit := some [chosen], a := some [value], b := some [value]} =
          ((if selectable value value then
            (bit chosen).map fun set => [if set then value else value] else none) <|> none) := rfl
    rw [shape, ite_eq_left same]
    rcases zeroOne with rfl | rfl <;> rfl

/-- Whether an assignment satisfies every row. -/
def accepts (values : Values) (rows : List Json) : _root_.Bool :=
  rows.all fun raw =>
    isInput raw ||
      decide (nativeRows (parameters raw) (operands values raw) = some ((outputs raw).map values))

theorem accepts_iff {values : Values} {rows : List Json} :
    accepts values rows = true ↔ Accepts nativeRows values rows := by
  simp [accepts, Accepts, Holds]

/-- The length named by a fixed byte string type. -/
private def bytesLength (type : String) : Option Nat :=
  ((type.dropPrefix? "Bytes<").bind (·.dropSuffix? ">")).bind (·.toNat?)

/-- Decode one input of a named native type from its canonical field encoding. -/
def decodeInput (type : String) (stream : List Nat) : Option (Value × List Nat) :=
  match bytesLength type, type, stream with
  | some length, _, _ =>
    let count := bytesChunkCount length
    (unpack length ((stream.take count).map .native)).map fun bytes =>
      (.bytes length bytes, stream.drop count)
  | _, "Scalar<BLS12-381>", value :: rest => some (.native value, rest)
  | _, "Bool", value :: rest => (bit (.native value)).map fun set => (.bool set, rest)
  | _, "Byte", value :: rest => if value < 256 then some (.uint 255 value, rest) else none
  | _, "Scalar<Jubjub>", value :: rest =>
    if value < Jubjub.scalarOrder then some (.jubjubScalar value, rest) else none
  | _, _, _ => none

/-- The value of an input whose guard is off. -/
def absentInput (type : String) : Option Value :=
  (decodeInput type (List.replicate (bytesChunkCount ((bytesLength type).getD 1)) 0)).map (·.1)

/-- An execution so far: what each name holds and what each stream has left. -/
structure Machine where
  held : Std.HashMap String Value := {}
  publicStream : List Nat := []
  privateStream : List Nat := []

def Machine.values (machine : Machine) : Values := fun name => machine.held.getD name (.bool false)

private def Machine.receive (machine : Machine) (raw : Json) : Option Machine := do
  let type ← (field raw "type").bind (·.getStr?.toOption)
  let [name] := outputs raw | none
  let active ← match field raw "guard" with
    | none | some .null => some true
    | some _ => match readField machine.values raw "guard" with
      | some [value] => bit value
      | _ => none
  if !active then return {machine with held := machine.held.insert name (← absentInput type)}
  if opcode raw == some "public_input" then
    let (value, rest) ← decodeInput type machine.publicStream
    return {machine with held := machine.held.insert name value, publicStream := rest}
  let (value, rest) ← decodeInput type machine.privateStream
  return {machine with held := machine.held.insert name value, privateStream := rest}

/-- Run one row. -/
def Machine.step (machine : Machine) (raw : Json) : Option Machine := do
  if isInput raw then machine.receive raw else
    let results ← nativeRows (parameters raw) (operands machine.values raw)
    guard (results.length == (outputs raw).length)
    let pairs := (outputs raw).zip results
    return {machine with
      held := pairs.foldl (fun held (name, value) => held.insert name value) machine.held}

/-- Run rows in order. A failure gives the position of the row that stopped. -/
def Machine.run (machine : Machine) (rows : List Json) : Except Nat Machine :=
  rows.zipIdx.foldlM (init := machine) fun machine (raw, index) =>
    match machine.step raw with
    | some next => .ok next
    | none => .error index

end Noctium.Verification.ReuseEvaluator
