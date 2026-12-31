import proofs.ConfidentialTokenNativeLocate

namespace OpenZeppelinPort.ConfidentialTokenNative

open Noctium Verification NativeRelation NativeRelationJson
open Zkir (Constraint Witness littleEndian)
open ConfidentialTokenMintCreditCompleteness (high low)
open Zkir.Constraint (Holds)

variable {ctx : EvalContext} {hash : Hash} {w : Witness} {steps : List Constraint}

private theorem comparisons_mem {a : Operand} {limit width : Nat} {step : Constraint}
    (mem : step ∈ comparisons steps a limit width) : step ∈ steps ∧
      ∃ d, step = (.assert (.reference d)) ∧
        Constraint.lessThan a (.immediate (scalar limit)) width d ∈ steps := by
  obtain ⟨s, inside, found⟩ := List.mem_filterMap.mp mem
  obtain ⟨d, _, found⟩ := List.exists_of_findSome?_eq_some found
  dsimp only at found
  split at found <;> cases found
  rename_i both
  exact ⟨both.2, d, rfl, both.1 ▸ inside⟩

theorem limit_rows (defined : ∀ step ∈ steps, Defines ctx w step) {maximum : Nat}
    {a : Operand} {rows : List Constraint} (found : limitRows steps maximum a = some rows)
    (small : maximum ≤ ScalarPolicy.maxUint) :
    (∀ step ∈ rows, step ∈ steps) ∧
      ((∀ step ∈ rows, Holds ctx hash w step) ↔ (a.read w.native).val ≤ maximum) := by
  obtain ⟨_, range, found⟩ := Option.bind_eq_some_iff.mp found
  have range : Constraint.bits a (Nat.log2 maximum + 1) ∈ steps := by simpa [guard] using range
  split at found
  · rename_i power
    cases found
    refine ⟨by simpa using range, ?_⟩
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    change (a.read w.native).val < _ ↔ _
    rw [← power]
    exact Nat.lt_succ_iff
  · obtain ⟨_, room, found⟩ := Option.bind_eq_some_iff.mp found
    obtain ⟨_, some_, found⟩ := Option.bind_eq_some_iff.mp found
    cases found
    have room : maximum + 1 < 2 ^ (Nat.log2 maximum + 1) := by simpa [guard] using room
    have some_ : comparisons steps a (maximum + 1) (Nat.log2 maximum + 1) ≠ [] := by
      simpa [guard] using some_
    refine ⟨List.forall_mem_cons.mpr ⟨range, fun _ mem => (comparisons_mem mem).1⟩, ?_⟩
    have fits : maximum + 1 < Field.modulus :=
      Nat.lt_of_le_of_lt (Nat.succ_le_succ small) (by decide)
    have bound : ((Operand.immediate (scalar (maximum + 1))).read w.native).val = maximum + 1 :=
      scalar_no_wrap _ fits
    have compared : (a.read w.native).val < 2 ^ (Nat.log2 maximum + 1) →
        ∀ step ∈ comparisons steps a (maximum + 1) (Nat.log2 maximum + 1),
          (Holds ctx hash w step ↔ (a.read w.native).val < maximum + 1) := by
      intro within step mem
      obtain ⟨_, d, rfl, at_⟩ := comparisons_mem mem
      have fixed := defined _ at_ _ (List.mem_cons_self ..)
      simp only [Has, bound] at fixed
      change w.native d ≠ zero ↔ _
      rw [fixed within room]
      by_cases below : (a.read w.native).val < maximum + 1
      · simp only [below, iff_true]
        decide
      · simp only [below, iff_false]
        decide
    rw [List.forall_mem_cons]
    change (a.read w.native).val < _ ∧ _ ↔ _
    constructor
    · rintro ⟨within, all⟩
      obtain ⟨step, mem⟩ := List.exists_mem_of_ne_nil _ some_
      exact Nat.le_of_lt_succ ((compared within step mem).mp (all step mem))
    · intro le
      have within : (a.read w.native).val < 2 ^ (Nat.log2 maximum + 1) := by omega
      exact ⟨within, fun step mem => (compared within step mem).mpr (Nat.lt_succ_of_le le)⟩

theorem limit_known (defined : ∀ step ∈ steps, Defines ctx w step) {maximum : Nat}
    {a : Operand} (small : maximum ≤ ScalarPolicy.maxUint)
    (within : (a.read w.native).val ≤ maximum) :
    ∀ step ∈ (limitRows steps maximum a).getD [], Holds ctx hash w step := by
  cases found : limitRows steps maximum a with
  | none => simp
  | some rows => exact (limit_rows defined found small).2.mpr within

theorem widening_known (defined : ∀ step ∈ steps, Defines ctx w step) {maximum : Nat}
    {a : Operand} (small : maximum ≤ ScalarPolicy.maxUint)
    (within : (a.read w.native).val ≤ maximum) :
    ∀ step ∈ wideningRows steps maximum a, Holds ctx hash w step := by
  unfold wideningRows
  cases found : limitRows steps maximum a with
  | some rows => exact (limit_rows defined found small).2.mpr within
  | none =>
    simp only [Option.getD]
    split
    · rename_i room
      intro step mem
      obtain ⟨_, d, rfl, at_⟩ := comparisons_mem mem
      have fixed := defined _ at_ _ (List.mem_cons_self ..)
      have fits : maximum + 1 < Field.modulus :=
        Nat.lt_of_le_of_lt (Nat.succ_le_succ small) (by decide)
      have bound : ((Operand.immediate (scalar (maximum + 1))).read w.native).val = maximum + 1 :=
        scalar_no_wrap _ fits
      simp only [Has, bound] at fixed
      change w.native d ≠ zero
      rw [fixed (Nat.lt_trans (Nat.lt_succ_of_le within) room) room]
      simp only [Nat.lt_succ_of_le within]
      decide
    · simp

variable {Γ : Symbols} {env : EvalEnv} {ty : Ty}

/-- Each located name is bound in the source environment to the value its wires hold. -/
def Bound (ctx : EvalContext) (w : Witness) (Γ : Symbols) (env : EvalEnv) : Prop :=
  ∀ name ty rep, Γ.lookup name = some (ty, rep) →
    ∃ v, env.lookup name = some (Value.pack ty v) ∧ rep.Is ctx w ty v

structure Found.Ok (ctx : EvalContext) (hash : Hash) (w : Witness) (f : Found) : Prop where
  rows : ∀ step ∈ f.rows, Holds ctx hash w step
  bits : ∀ a ∈ f.bits, a.read w.native = zero ∨ a.read w.native = one

theorem wire_mem {form : String → Constraint} {d : String} (h : wire steps form = some d) :
    form d ∈ steps := by
  obtain ⟨s, mem, found⟩ := List.exists_of_findSome?_eq_some h
  have := List.find?_some found
  simp only [decide_eq_true_eq] at this
  exact this ▸ mem

theorem bind_ok {α β : Type} {x : Except String α} {g : α → Except String β} {b : β}
    (h : (x >>= g) = .ok b) : ∃ a, x = .ok a ∧ g a = .ok b := by
  cases x with
  | error _ => cases h
  | ok a => exact ⟨a, rfl, h⟩

theorem bind_some {α β : Type} {x : Option α} {g : α → Option β} {b : β}
    (h : (x >>= g) = some b) : ∃ a, x = some a ∧ g a = some b :=
  Option.bind_eq_some_iff.mp h

/-- Requires decoded points to have the supplied affine coordinates. -/
def Coordinates (ctx : EvalContext) : Prop :=
  ∀ {x y p}, ctx.jubjub.fromCoordinates x y = .ok p → p = (x, y)

/-- Either every row accepts or the source evaluation succeeds. -/
def Good (ctx : EvalContext) (hash : Hash) (w : Witness) (steps : List Constraint)
    {α : Type} (r : Except String α) : Prop :=
  (∀ step ∈ steps, Holds ctx hash w step) ∨ (Coordinates ctx ∧ ∃ v, r = .ok v)

theorem Good.bind {α β : Type} {r : Except String α} {g : α → Except String β}
    (h : Good ctx hash w steps (r >>= g)) : Good ctx hash w steps r :=
  h.imp id fun ⟨law, _, eq⟩ => let ⟨a, ok, _⟩ := bind_ok eq; ⟨law, a, ok⟩

theorem Good.after {α β : Type} {r : Except String α} {g : α → Except String β} {a : α}
    (h : Good ctx hash w steps (r >>= g)) (ok : r = .ok a) : Good ctx hash w steps (g a) := by
  rwa [ok] at h

theorem then_ok {α β : Type} {r : Except String α} {g : α → Except String β} {a : α}
    {b : β} (ok : r = .ok a) (h : g a = .ok b) : (r >>= g) = .ok b := by rw [ok]; exact h

/-- The claim of `locate_sound` for one expression. -/
def SoundAt (ctx : EvalContext) (hash : Hash) (w : Witness) (steps : List Constraint)
    (fuel : Nat) {ty : Ty} (e : Expr ty) : Prop :=
  ∀ {Γ : Symbols} {env : EvalEnv} {f : Found}, locate steps fuel Γ e = some f →
    Bound ctx w Γ env → Good ctx hash w steps (e.eval ctx env) →
    ∃ v, e.eval ctx env = .ok v ∧ f.rep.Is ctx w ty v ∧ f.Ok ctx hash w

abbrev Sound (ctx : EvalContext) (hash : Hash) (w : Witness) (steps : List Constraint)
    (fuel : Nat) : Prop :=
  ∀ {ty : Ty} {e : Expr ty}, SoundAt ctx hash w steps fuel e

variable {fuel : Nat}

theorem sum_value (defined : ∀ step ∈ steps, Defines ctx w step) {a b c : Operand}
    (found : sumOf steps a b = some c) :
    c.read w.native = scalar ((a.read w.native).val + (b.read w.native).val) := by
  unfold sumOf at found
  split at found
  · rename_i d at_
    cases found
    exact defined _ (wire_mem at_) _ (List.mem_cons_self ..)
  · split at found
    · rename_i eq
      cases found
      subst eq
      change _ = scalar (0 + _)
      rw [Nat.zero_add, scalar_val]
    · split at found <;> cases found
      rename_i eq
      subst eq
      change _ = scalar (_ + 0)
      rw [Nat.add_zero, scalar_val]

private def readBytes (w : Witness) (args : List Operand) : List Nat :=
  args.map fun a => (a.read w.native).val

private theorem shiftBytes_value (defined : ∀ step ∈ steps, Defines ctx w step)
    {a b : Operand} {skip : Nat} (found : shiftBytes steps skip a = some b) :
    b.read w.native = scalar (256 ^ skip * (a.read w.native).val) := by
  unfold shiftBytes at found
  split at found
  · cases found
    rename_i h
    rcases h with rfl | rfl
    · simp [scalar_val]
    · change zero = scalar (_ * 0)
      rw [Nat.mul_zero]; rfl
  obtain ⟨d, row, eq⟩ := bind_some found
  cases eq
  have mul : w.native d = scalar ((scalar (256 ^ skip)).val * (a.read w.native).val) :=
    defined _ (wire_mem row) _ (List.mem_cons_self ..)
  rw [Operand.read, mul]
  exact Fin.ext (Nat.mod_mul_mod ..)

private theorem packChunk_value (defined : ∀ step ∈ steps, Defines ctx w step)
    {args : List Operand} {skip : Nat} {a : Operand}
    (found : packChunk steps skip args = some a) :
    a.read w.native = scalar (256 ^ skip * littleEndianValue (readBytes w args)) := by
  induction args generalizing skip a with
  | nil =>
    cases found
    rw [show readBytes w [] = [] from rfl, littleEndianValue, Nat.mul_zero]; rfl
  | cons b rest ih =>
    rw [packChunk] at found
    change _ = scalar (_ * littleEndianValue ((b.read w.native).val :: readBytes w rest))
    rw [littleEndianValue]
    split at found
    · rename_i h
      subst b
      change _ = scalar (_ * (0 + _))
      rw [Nat.zero_add, ← Nat.mul_assoc, ← Nat.pow_succ]
      exact ih found
    obtain ⟨tail, rec_, found⟩ := bind_some found
    obtain ⟨scaled, shift, found⟩ := bind_some found
    obtain ⟨sum, add, result⟩ := bind_some found
    rw [shiftBytes_value defined result, sum_value defined add, shiftBytes_value defined shift,
      ih rec_, Nat.pow_zero, Nat.one_mul, Nat.pow_one]
    apply Fin.ext
    simp only [scalar, Nat.mul_mod_mod, Nat.add_mod_mod]

private structure ByteRun.Valid (ctx : EvalContext) (hash : Hash) (w : Witness)
    (n : Nat) (v : List Nat) (run : ByteRun) : Prop where
  size : v.length = n
  small : ∀ b ∈ v, b < 256
  value : readBytes w run.args = v
  rows : ∀ step ∈ run.rows, Holds ctx hash w step
  bits : ∀ a ∈ run.bits, a.read w.native = zero ∨ a.read w.native = one

private theorem alignRun_sound (defined : ∀ step ∈ steps, Defines ctx w step)
    {n : Nat} {v : List Nat} {run : ByteRun} {f : Found}
    (valid : run.Valid ctx hash w n v) (found : alignRun steps n run = some f) :
    f.rep.Is ctx w (.bytes n) v ∧ f.Ok ctx hash w := by
  obtain ⟨_, size, afterSize⟩ := bind_some found
  have size : n = 32 := by simpa [guard] using size
  subst n
  obtain ⟨hi, top, found⟩ := bind_some afterSize
  obtain ⟨lo, packed, eq⟩ := bind_some found
  cases eq
  refine ⟨⟨⟨valid.size, valid.small⟩, ?_, ?_⟩, valid.rows, valid.bits⟩
  · simp [high, ← valid.value, readBytes, top, scalar_val]
  · rw [packChunk_value defined packed, Nat.pow_zero, Nat.one_mul]
    simp [low, ← valid.value, readBytes, List.map_take]

private theorem literalRun_sound {n : Nat} {values : List Nat} {run : ByteRun}
    (found : literalRun n values = some run) :
    (Expr.bytesLiteral n values).eval ctx env = .ok values ∧ run.Valid ctx hash w n values := by
  obtain ⟨_, ok, eq⟩ := bind_some found
  cases eq
  have ok : (n ≤ maxByteLiteralLength && values.length == n && values.all (· ≤ 255)) =
      Bool.true := by simpa [guard, and_assoc] using ok
  refine ⟨by simp only [Expr.eval, ok, ite_true]; rfl, ?_⟩
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at ok
  refine ⟨ok.1.2, fun b mem => Nat.lt_succ_of_le (ok.2 b mem), ?_, by simp, by simp⟩
  simp only [readBytes, List.map_map, Function.comp_def, Operand.read]
  exact List.map_congr_left (l := values) (g := id) (fun b mem =>
    scalar_no_wrap b (Nat.lt_of_le_of_lt (ok.2 b mem) (by decide))) |>.trans (List.map_id _)

private theorem byteRun_sound (modulus : ctx.modulus = Field.modulus)
    (ih : Sound ctx hash w steps fuel) {n depth : Nat} {e : Expr (.bytes n)} {run : ByteRun}
    (found : byteRun (fun x => locate steps fuel Γ x) depth e = some run)
    (bound : Bound ctx w Γ env) (good : Good ctx hash w steps (e.eval ctx env)) :
    ∃ v, e.eval ctx env = .ok v ∧ run.Valid ctx hash w n v := by
  fun_induction byteRun (fun x => locate steps fuel Γ x) depth e generalizing run
  case case1 => contradiction
  case case2 => exact ⟨_, literalRun_sound found⟩
  case case3 =>
    unfold widenedRun at found
    split at found <;> try contradiction
    rename_i m value
    obtain ⟨_, small, found⟩ := bind_some found
    have small : m ≤ 255 := by simpa [guard] using small
    obtain ⟨f, located, found⟩ := bind_some found
    split at found <;> try contradiction
    rename_i a rep
    cases found
    rw [Expr.eval, Expr.eval] at good ⊢
    obtain ⟨x, ok, is, fine⟩ := ih located bound good.bind.bind
    rw [rep] at is
    have lt : x < 256 := Nat.lt_succ_of_le (Nat.le_trans is.2.2 small)
    have fits : x < ctx.modulus := by
      rw [modulus]
      exact Nat.lt_trans lt (show (256 : Nat) < Field.modulus by decide)
    have castOk : (Expr.cast .native value).eval ctx env = .ok x := by
      rw [Expr.eval, ok]
      exact ite_eq_left fits
    have bytes : nativeFieldBytesLE x = x :: List.replicate 31 0 := by
      change littleEndian x 32 = _
      rw [littleEndian, Nat.mod_eq_of_lt lt, Nat.div_eq_of_lt lt]
      rfl
    refine ⟨x :: List.replicate 31 0, ?_, rfl, ?_, ?_, fine.rows, fine.bits⟩
    · rw [← bytes]
      rw [Expr.eval] at castOk
      exact then_ok castOk rfl
    · simp [lt]
    · simp [readBytes, Operand.read, zero]
      exact is.1
  case case4 =>
    rename_i length value start stop rec_
    obtain ⟨_, range, found⟩ := bind_some found
    have range : start ≤ stop ∧ stop ≤ length := by simpa [guard] using range
    obtain ⟨part, located, eq⟩ := bind_some found
    cases eq
    rw [Expr.eval] at good ⊢
    obtain ⟨v, ok, valid⟩ := rec_ located good.bind
    refine ⟨(v.drop start).take (stop - start), then_ok ok ?_, ?_, ?_, ?_, valid.rows, valid.bits⟩
    · simp [valid.size, Nat.not_lt.mpr range.1, Nat.not_lt.mpr range.2, pure, Except.pure]
    · rw [List.length_take_of_le]
      rw [List.length_drop, valid.size]; omega
    · exact fun b mem => valid.small b (List.mem_of_mem_drop (List.mem_of_mem_take mem))
    · simp only [readBytes, List.map_take, List.map_drop, ← valid.value]
  case case5 =>
    rename_i left right first second
    obtain ⟨a, one, found⟩ := bind_some found
    obtain ⟨b, two, eq⟩ := bind_some found
    cases eq
    rw [Expr.eval] at good ⊢
    obtain ⟨x, ok, u⟩ := first one good.bind
    obtain ⟨y, ok', v⟩ := second two (good.after ok).bind
    exact ⟨x ++ y, then_ok ok (then_ok ok' rfl), by rw [List.length_append, u.size, v.size],
      List.forall_mem_append.mpr ⟨u.small, v.small⟩, by simp [readBytes, ← u.value, ← v.value],
      List.forall_mem_append.mpr ⟨u.rows, v.rows⟩, List.forall_mem_append.mpr ⟨u.bits, v.bits⟩⟩
  all_goals contradiction

theorem sound_run (defined : ∀ step ∈ steps, Defines ctx w step)
    (modulus : ctx.modulus = Field.modulus) (ih : Sound ctx hash w steps fuel)
    {n : Nat} {e : Expr (.bytes n)}
    (same : ∀ Γ, locate steps (fuel + 1) Γ e =
      locateRun steps (fun x => locate steps fuel Γ x) fuel e) :
    SoundAt ctx hash w steps (fuel + 1) e := by
  intro Γ env f found bound good
  rw [same] at found
  obtain ⟨run, located, aligned⟩ := bind_some found
  obtain ⟨v, ok, valid⟩ := byteRun_sound modulus ih located bound good
  exact ⟨v, ok, alignRun_sound defined valid aligned⟩

end OpenZeppelinPort.ConfidentialTokenNative
