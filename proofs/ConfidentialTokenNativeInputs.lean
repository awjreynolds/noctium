import proofs.ConfidentialTokenNativeExpression

/-! Locate the typed inputs of a source call.

Circuit inputs and ledger reads reach the circuit as field elements. Each typed
value has a fixed wire spelling and a fixed list of rows that check it. -/
namespace OpenZeppelinPort.ConfidentialTokenNative

open Noctium Verification NativeRelation NativeRelationJson
open ConfidentialTokenMintRelation (Row)
open ConfidentialTokenMintNativeMeaning (Witness ValidPoint ValidDigest littleEndian)
open ConfidentialTokenMintCreditCompleteness (high low)

def byteWire (name : String) (i : Nat) : String := s!"%input_{name}_byte_{i}"

/-- The input wires of one typed value, in transcript order. -/
def inputWires (name : String) (visibility : Visibility) : Ty → List String
  | .jubjubPoint => ["%input_" ++ name ++ "_x", "%input_" ++ name ++ "_y"]
  | .bytes _ => match visibility with
    | .«public» => ["%input__noctium_bytes32_" ++ name ++ "_high",
        "%input__noctium_bytes32_" ++ name ++ "_low31"]
    | .«private» => (List.range 32).map (byteWire name)
  | _ => ["%input_" ++ name]

/-- The transcript values of one typed value. -/
def encode (visibility : Visibility) : (ty : Ty) → ty.Denote → List Scalar
  | .native, n | .uint _, n => [scalar n]
  | .bool, b => [bit b]
  | .jubjubPoint, p => [scalar p.1, scalar p.2]
  | .bytes _, bs => match visibility with
    | .«public» => [scalar (high bs), scalar (low bs)]
    | .«private» => bs.map scalar
  | _, _ => []

/-- The packed value of private bytes `30 - k` to `30`. -/
def packedBytes (steps : List Step) (name : String) : Nat → Option Operand
  | 0 => some (.reference (byteWire name 30))
  | k + 1 => do
    let before ← packedBytes steps name k
    let shifted ← wire steps fun d => instr (.mul (.immediate (scalar 256)) before d)
    let d ← wire steps fun d =>
      instr (.add (.reference (byteWire name (29 - k))) (.reference shifted) d)
    return .reference d

def width (steps : List Step) (wire : String) (bits : Nat) : Option Step := do
  guard (instr (.bits (.reference wire) bits) ∈ steps)
  return instr (.bits (.reference wire) bits)

def locateInput (steps : List Step) (name : String) (visibility : Visibility) (ty : Ty) :
    Option Found :=
  match ty with
  | .native => return ⟨.field (.reference ("%input_" ++ name)), [], []⟩
  | .bool => do
    let a := Operand.reference ("%input_" ++ name)
    guard (instr (.boolean a) ∈ steps)
    return ⟨.field a, [instr (.boolean a)], [a]⟩
  | .uint maximum => do
    let k := Nat.log2 (maximum + 1)
    guard (maximum + 1 = 2 ^ k ∧ maximum ≤ ScalarPolicy.maxUint)
    return ⟨.field (.reference ("%input_" ++ name)), [← width steps ("%input_" ++ name) k], []⟩
  | .jubjubPoint => do
    let x := "%input_" ++ name ++ "_x"
    let y := "%input_" ++ name ++ "_y"
    let d ← wire steps fun d => row (.fromCoordinates (.reference x) (.reference y) d)
    let (u, v) ← wires steps fun u v => row (.intoCoordinates d u v)
    return ⟨.point d, [row (.fromCoordinates (.reference x) (.reference y) d),
      row (.intoCoordinates d u v), instr (.equal (.reference x) (.reference u)),
      instr (.equal (.reference y) (.reference v))], []⟩
  | .bytes 32 => match visibility with
    | .«public» => do
      let hi := "%input__noctium_bytes32_" ++ name ++ "_high"
      let lo := "%input__noctium_bytes32_" ++ name ++ "_low31"
      return ⟨.bytes (.reference hi) (.reference lo),
        [← width steps hi 8, ← width steps lo 248], []⟩
    | .«private» => do
      let rows ← (List.range 32).mapM fun i => width steps (byteWire name i) 8
      return ⟨.bytes (.reference (byteWire name 31)) (← packedBytes steps name 30), rows, []⟩
  | _ => none

variable {ctx : EvalContext} {hash : Hash} {w : Witness} {steps : List Step}
  {name : String} {visibility : Visibility}

/-- What the source knows about a typed value that arrives in the transcript. The
native circuit decodes a point from its coordinates, and the source receives it. -/
def Admitted (ctx : EvalContext) : (ty : Ty) → ty.Denote → Prop
  | .jubjubPoint, p => ValidPoint ctx p ∧ ctx.jubjub.fromCoordinates p.1 p.2 = .ok p
  | ty, v => (mint_semantics_helper% canonical) ctx ty v = Bool.true

theorem width_mem {wire : String} {bits : Nat} {step : Step}
    (h : width steps wire bits = some step) :
    step = instr (.bits (.reference wire) bits) ∧ step ∈ steps := by
  unfold width at h
  obtain ⟨_, mem, eq⟩ := Option.bind_eq_some_iff.mp h
  cases eq
  exact ⟨rfl, by simpa [guard] using mem⟩

def byteAt (w : Witness) (name : String) (i : Nat) : Nat := (w.native (byteWire name i)).val

theorem packedBytes_value (defined : ∀ step ∈ steps, Defines ctx w step)
    (small : ∀ i < 32, byteAt w name i < 256) :
    ∀ k ≤ 30, ∀ a, packedBytes steps name k = some a →
      (a.read w.native).val =
        littleEndianValue ((List.range' (30 - k) (k + 1)).map (byteAt w name)) ∧
      (a.read w.native).val < 256 ^ (k + 1) := by
  intro k
  induction k with
  | zero =>
    intro _ a eq
    cases eq
    refine ⟨by simp [littleEndianValue, Operand.read, byteAt], small 30 (by decide)⟩
  | succ k ih =>
    intro le a eq
    obtain ⟨before, one, eq⟩ := Option.bind_eq_some_iff.mp eq
    obtain ⟨shifted, two, eq⟩ := Option.bind_eq_some_iff.mp eq
    obtain ⟨d, three, eq⟩ := Option.bind_eq_some_iff.mp eq
    cases eq
    obtain ⟨value, bound⟩ := ih (by omega) before one
    have mul : w.native shifted = scalar ((scalar 256).val * (before.read w.native).val) :=
      defined _ (wire_mem two) _ (List.mem_cons_self ..)
    have add : w.native d = scalar (byteAt w name (29 - k) + (w.native shifted).val) :=
      defined _ (wire_mem three) _ (List.mem_cons_self ..)
    have byte := small (29 - k) (by omega)
    have wide : 256 ^ (k + 1 + 1) < Field.modulus :=
      Nat.lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) (show k + 1 + 1 ≤ 31 by omega))
        (by decide)
    rw [Nat.pow_succ] at wide ⊢
    rw [show (scalar 256).val = 256 by decide] at mul
    rw [mul, scalar_no_wrap _ (by omega)] at add
    have result := congrArg Fin.val add
    rw [scalar_no_wrap _ (by omega)] at result
    change (w.native d).val = _ ∧ (w.native d).val < _
    rw [result]
    refine ⟨?_, by omega⟩
    rw [show 30 - (k + 1) = 29 - k by omega, List.range'_succ, List.map_cons, littleEndianValue,
      show 29 - k + 1 = 30 - k by omega, ← value]

/-- The transcript carries this value on the input's wires. -/
structure Carries (ctx : EvalContext) (w : Witness) (name : String) (visibility : Visibility)
    (ty : Ty) (v : ty.Denote) : Prop where
  admitted : Admitted ctx ty v
  wires : (inputWires name visibility ty).map w.native = encode visibility ty v

/-- Every row accepts, or the transcript carries an admitted source value. -/
private def Supplied (ctx : EvalContext) (hash : Hash) (w : Witness) (steps : List Step)
    (name : String) (visibility : Visibility) (ty : Ty) : Prop :=
  (∀ step ∈ steps, Holds ctx hash w step) ∨ ∃ v, Carries ctx w name visibility ty v

private abbrev Located (ctx : EvalContext) (hash : Hash) (w : Witness) (name : String)
    (visibility : Visibility) (ty : Ty) (f : Found) : Prop :=
  ∃ v, Carries ctx w name visibility ty v ∧ f.rep.Is ctx w ty v ∧ f.Ok ctx hash w

private theorem guarded {p : Prop} [Decidable p] {α : Type} {g : Option α} {a : α}
    (h : (guard p >>= fun _ => g) = some a) : p ∧ g = some a := by
  obtain ⟨_, ok, eq⟩ := Option.bind_eq_some_iff.mp h
  exact ⟨by simpa [guard] using ok, eq⟩

private theorem digest_bytes {lo hi : Scalar} (small : hi.val < 2 ^ 8) :
    ∀ b ∈ littleEndian lo.val 31 ++ [hi.val], b < 256 := by
  have bytes (n k : Nat) : ∀ b ∈ littleEndian n k, b < 256 := by
    induction k generalizing n with
    | zero => simp [littleEndian]
    | succ k ih => exact List.forall_mem_cons.mpr ⟨Nat.mod_lt _ (by decide), ih _⟩
  intro b mem
  rcases List.mem_append.mp mem with h | h
  · exact bytes _ _ b h
  · rw [List.mem_singleton.mp h]; exact small

private theorem canonical_digest {v : List Nat} (valid : ValidDigest v) :
    (mint_semantics_helper% canonical) ctx (.bytes 32) v = Bool.true := by
  simp only [canonical_eq, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq]
  exact ⟨valid.1, fun b m => Nat.le_of_lt_succ (valid.2 b m)⟩

private theorem mapM_mem {α β : Type} {f : α → Option β} {xs : List α} {ys : List β}
    (h : xs.mapM f = some ys) : ∀ y ∈ ys, ∃ x ∈ xs, f x = some y := by
  induction xs generalizing ys with
  | nil => cases h; simp
  | cons x xs ih =>
    rw [List.mapM_cons] at h
    obtain ⟨y, one, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨rest, two, eq⟩ := Option.bind_eq_some_iff.mp h
    cases eq
    refine List.forall_mem_cons.mpr ⟨⟨x, List.mem_cons_self .., one⟩, fun z m => ?_⟩
    obtain ⟨u, mem, eq⟩ := ih two z m
    exact ⟨u, List.mem_cons_of_mem _ mem, eq⟩

private theorem mapM_some {α β : Type} {f : α → Option β} {xs : List α} {ys : List β}
    (h : xs.mapM f = some ys) : ∀ x ∈ xs, ∃ y, f x = some y := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    rw [List.mapM_cons] at h
    obtain ⟨y, one, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨rest, two, _⟩ := Option.bind_eq_some_iff.mp h
    exact List.forall_mem_cons.mpr ⟨⟨y, one⟩, ih two⟩

private theorem input_native (modulus : ctx.modulus = Field.modulus) {f : Found}
    (found : locateInput steps name visibility .native = some f) :
    Located ctx hash w name visibility .native f := by
  cases found
  let v := w.native ("%input_" ++ name)
  have fits : v.val < ctx.modulus := by rw [modulus]; exact v.isLt
  refine ⟨v.val, ⟨?_, ?_⟩, rfl, by simp, by simp⟩
  · change (mint_semantics_helper% canonical) ctx .native v.val = Bool.true
    simpa [canonical_eq] using fits
  · simp [inputWires, encode, v, scalar_val]

private theorem input_bool {f : Found}
    (found : locateInput steps name visibility .bool = some f)
    (good : Supplied ctx hash w steps name visibility .bool) :
    Located ctx hash w name visibility .bool f := by
  obtain ⟨mem, eq⟩ := guarded found
  cases eq
  have flag : ∃ b, w.native ("%input_" ++ name) = bit b := by
    rcases good with all | ⟨v, carries⟩
    · rcases all _ mem with h | h
      · exact ⟨Bool.false, h⟩
      · exact ⟨Bool.true, h⟩
    · exact ⟨v, by simpa [inputWires, encode] using carries.wires⟩
  obtain ⟨b, eq⟩ := flag
  have held : w.native ("%input_" ++ name) = zero ∨ w.native ("%input_" ++ name) = one := by
    rw [eq]; cases b
    · exact Or.inl rfl
    · exact Or.inr rfl
  exact ⟨b, ⟨rfl, by simp [inputWires, encode, eq]⟩, eq,
    List.forall_mem_singleton.mpr held, List.forall_mem_singleton.mpr held⟩

private theorem input_uint (modulus : ctx.modulus = Field.modulus) {maximum : Nat} {f : Found}
    (found : locateInput steps name visibility (.uint maximum) = some f)
    (good : Supplied ctx hash w steps name visibility (.uint maximum)) :
    Located ctx hash w name visibility (.uint maximum) f := by
  obtain ⟨⟨size, small⟩, found⟩ := guarded found
  obtain ⟨step, range, eq⟩ := Option.bind_eq_some_iff.mp found
  cases eq
  obtain ⟨rfl, mem⟩ := width_mem range
  have bound : (w.native ("%input_" ++ name)).val < maximum + 1 := by
    rcases good with all | ⟨v, carries⟩
    · have h : (w.native ("%input_" ++ name)).val < 2 ^ Nat.log2 (maximum + 1) := all _ mem
      omega
    · have admitted : (mint_semantics_helper% canonical) ctx (.uint maximum) v = Bool.true :=
        carries.admitted
      simp only [canonical_eq, Bool.and_eq_true, decide_eq_true_eq] at admitted
      have eq : w.native ("%input_" ++ name) = scalar v := by
        simpa [inputWires, encode] using carries.wires
      rw [eq, scalar_no_wrap _ (modulus ▸ admitted.2)]
      exact Nat.lt_succ_of_le admitted.1.2
  have is : (Rep.field (.reference ("%input_" ++ name))).Is ctx w (.uint maximum)
      (w.native ("%input_" ++ name)).val := ⟨rfl, small, Nat.le_of_lt_succ bound⟩
  refine ⟨_, ⟨is.canonical modulus, by simp [inputWires, encode, scalar_val]⟩, is, ?_, by simp⟩
  simpa [Holds, ConfidentialTokenBurnFrom.Relation.Holds,
    ConfidentialTokenMintNativeMeaning.Holds, Instruction.Holds, Operand.read, ← size] using bound

private theorem input_point {f : Found}
    (defined : ∀ step ∈ steps, Defines ctx w step)
    (found : locateInput steps name visibility .jubjubPoint = some f)
    (good : Supplied ctx hash w steps name visibility .jubjubPoint) :
    Located ctx hash w name visibility .jubjubPoint f := by
  obtain ⟨d, one, found⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨⟨u, v⟩, two, eq⟩ := Option.bind_eq_some_iff.mp found
  cases eq
  let x := w.native ("%input_" ++ name ++ "_x")
  let y := w.native ("%input_" ++ name ++ "_y")
  have here : w.point d = (x.val, y.val) := defined _ (wire_mem one) _ (List.mem_cons_self ..)
  have limbs := defined _ (wires_mem two)
  have left : w.native u = scalar x.val := by
    have := limbs (u, _) (List.mem_cons_self ..)
    rwa [Has, here] at this
  have right : w.native v = scalar y.val := by
    have := limbs (v, _) (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    rwa [Has, here] at this
  have decoded : ctx.jubjub.fromCoordinates x.val y.val = .ok (x.val, y.val) ∧
      ValidPoint ctx (x.val, y.val) := by
    rcases good with all | ⟨p, carries⟩
    · have := (all _ (wire_mem one)).2
      rwa [here] at this
    · obtain ⟨valid, run⟩ := carries.admitted
      have eqs := carries.wires
      simp only [inputWires, encode, List.map_cons, List.map_nil, List.cons.injEq, and_true] at eqs
      have ex : x.val = p.1 := by
        change (w.native _).val = _; rw [eqs.1]; exact scalar_no_wrap _ valid.1
      have ey : y.val = p.2 := by
        change (w.native _).val = _; rw [eqs.2]; exact scalar_no_wrap _ valid.2.1
      rw [ex, ey]
      exact ⟨run, valid⟩
  refine ⟨(x.val, y.val), ⟨⟨decoded.2, decoded.1⟩, by simp [inputWires, encode, scalar_val, x, y]⟩,
    ⟨here, decoded.2⟩, ?_, by simp⟩
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  refine ⟨⟨here, here.symm ▸ decoded⟩, ⟨here.symm ▸ decoded.2, ?_⟩, ?_, ?_⟩
  · rw [left, right, here, scalar_val, scalar_val]
  · change x = w.native u; rw [left, scalar_val]
  · change y = w.native v; rw [right, scalar_val]

private theorem input_public {f : Found}
    (found : locateInput steps name .«public» (.bytes 32) = some f)
    (good : Supplied ctx hash w steps name .«public» (.bytes 32)) :
    Located ctx hash w name .«public» (.bytes 32) f := by
  obtain ⟨a, one, found⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨b, two, eq⟩ := Option.bind_eq_some_iff.mp found
  cases eq
  obtain ⟨rfl, mem⟩ := width_mem one
  obtain ⟨rfl, mem'⟩ := width_mem two
  let hi := w.native ("%input__noctium_bytes32_" ++ name ++ "_high")
  let lo := w.native ("%input__noctium_bytes32_" ++ name ++ "_low31")
  have value : ∃ v, ValidDigest v ∧ hi = scalar (high v) ∧ lo = scalar (low v) := by
    rcases good with all | ⟨v, carries⟩
    · have top : hi.val < 2 ^ 8 := all _ mem
      have rest : lo.val < 2 ^ 248 := all _ mem'
      obtain ⟨first, second⟩ := digest_limbs (lo := lo) (hi := hi) rest rfl
      exact ⟨_, ⟨by simp [littleEndian], digest_bytes top⟩, second, first⟩
    · have admitted : (mint_semantics_helper% canonical) ctx (.bytes 32) v = Bool.true :=
        carries.admitted
      simp only [canonical_eq, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
        decide_eq_true_eq] at admitted
      have eqs := carries.wires
      simp only [inputWires, encode, List.map_cons, List.map_nil, List.cons.injEq, and_true] at eqs
      exact ⟨v, ⟨admitted.1, fun b m => Nat.lt_succ_of_le (admitted.2 b m)⟩, eqs⟩
  obtain ⟨v, valid, top, rest⟩ := value
  obtain ⟨small, upper, _⟩ := ConfidentialTokenMintSeedCompleteness.unpack valid
  have is : (Rep.bytes (.reference ("%input__noctium_bytes32_" ++ name ++ "_high"))
      (.reference ("%input__noctium_bytes32_" ++ name ++ "_low31"))).Is ctx w (.bytes 32) v :=
    ⟨valid, top, rest⟩
  refine ⟨v, ⟨canonical_digest valid, ?_⟩, is, ?_, by simp⟩
  · change [hi, lo] = _
    rw [top, rest]; rfl
  · refine List.forall_mem_cons.mpr ⟨?_, List.forall_mem_singleton.mpr ?_⟩
    · change hi.val < 2 ^ 8; rw [top]; exact upper
    · change lo.val < 2 ^ 248; rw [rest]; exact small

private theorem input_private {f : Found}
    (defined : ∀ step ∈ steps, Defines ctx w step)
    (found : locateInput steps name .«private» (.bytes 32) = some f)
    (good : Supplied ctx hash w steps name .«private» (.bytes 32)) :
    Located ctx hash w name .«private» (.bytes 32) f := by
  obtain ⟨rows, widths, found⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨lo, packed, eq⟩ := Option.bind_eq_some_iff.mp found
  cases eq
  have ranged : ∀ step ∈ rows, ∃ i < 32,
      step = instr (.bits (.reference (byteWire name i)) 8) ∧ step ∈ steps := by
    intro step mem
    obtain ⟨i, lt, eq⟩ := mapM_mem widths step mem
    exact ⟨i, List.mem_range.mp lt, width_mem eq⟩
  have small : ∀ i < 32, byteAt w name i < 256 := by
    intro i lt
    rcases good with all | ⟨v, carries⟩
    · obtain ⟨step, eq⟩ := mapM_some widths i (List.mem_range.mpr lt)
      obtain ⟨rfl, mem⟩ := width_mem eq
      exact all _ mem
    · have admitted : (mint_semantics_helper% canonical) ctx (.bytes 32) v = Bool.true :=
        carries.admitted
      simp only [canonical_eq, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
        decide_eq_true_eq] at admitted
      have at_ := congrArg (·[i]?) carries.wires
      have long : i < v.length := by rw [admitted.1]; exact lt
      simp only [inputWires, encode, List.map_map, List.getElem?_map, List.getElem?_range lt,
        List.getElem?_eq_getElem long, Option.map_some, Option.some.injEq] at at_
      have byte := Nat.lt_succ_of_le (admitted.2 _ (List.getElem_mem long))
      change (w.native (byteWire name i)).val < 256
      rw [show w.native (byteWire name i) = _ from at_,
        scalar_no_wrap _ (Nat.lt_trans byte (by decide))]
      exact byte
  let v := (List.range 32).map (byteAt w name)
  have valid : ValidDigest v := by
    refine ⟨by simp [v], fun b m => ?_⟩
    obtain ⟨i, lt, rfl⟩ := List.mem_map.mp m
    exact small i (List.mem_range.mp lt)
  obtain ⟨value, _⟩ := packedBytes_value defined small 30 (by decide) lo packed
  have rest : lo.read w.native = scalar (low v) := by
    rw [← scalar_val (lo.read w.native), value]; rfl
  have top : w.native (byteWire name 31) = scalar (high v) := (scalar_val _).symm
  refine ⟨v, ⟨canonical_digest valid, ?_⟩, ⟨valid, top, rest⟩, ?_, by simp⟩
  · simp only [inputWires, encode, v, List.map_map]
    exact List.map_congr_left fun i _ => (scalar_val _).symm
  · intro step mem
    obtain ⟨i, lt, rfl, _⟩ := ranged step mem
    exact small i lt

/-- Both directions for one typed input, as in `locate_sound`. -/
theorem locateInput_sound (modulus : ctx.modulus = Field.modulus)
    (defined : ∀ step ∈ steps, Defines ctx w step) {ty : Ty} {f : Found}
    (found : locateInput steps name visibility ty = some f)
    (good : (∀ step ∈ steps, Holds ctx hash w step) ∨ ∃ v, Carries ctx w name visibility ty v) :
    ∃ v, Carries ctx w name visibility ty v ∧ f.rep.Is ctx w ty v ∧ f.Ok ctx hash w := by
  cases ty with
  | native => exact input_native modulus found
  | bool => exact input_bool found good
  | uint maximum => exact input_uint modulus found good
  | jubjubPoint => exact input_point defined found good
  | bytes n =>
    by_cases h : n = 32
    · subst h
      cases visibility with
      | «public» => exact input_public found good
      | «private» => exact input_private defined found good
    · simp [locateInput, h] at found
  | _ => simp [locateInput] at found

end OpenZeppelinPort.ConfidentialTokenNative
