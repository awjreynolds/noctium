import proofs.EffectCallRows
import proofs.EffectCallSource

/-! Located operands of effects: ledger reads, keys, stored values and event payloads. -/
namespace Noctium.EffectCall

open Verification Verification.NativeRelation
open OpenZeppelinPort OpenZeppelinPort.ConfidentialTokenNative
open OpenZeppelinPort.ConfidentialTokenMintNativeMeaning (Witness ValidDigest littleEndian)
open OpenZeppelinPort.ConfidentialTokenMintCreditCompleteness (high low)

variable {ctx : EvalContext} {hash : Hash} {w : Witness} {steps : List Step} {Γ : Symbols}
  {env : EvalEnv}

/-! ### Transcript values -/

/-- The types that this check admits for inputs, returns and ledger reads. -/
def hosted : Ty → _root_.Bool
  | .native | .bool | .uint _ | .bytes 32 => Bool.true
  | _ => Bool.false

theorem scalar_inj {a b : Nat} (one : a < Field.modulus) (two : b < Field.modulus)
    (same : scalar a = scalar b) : a = b := by
  have := congrArg Fin.val same
  rwa [scalar_no_wrap _ one, scalar_no_wrap _ two] at this

private theorem bytes_inj {a b : List Nat} (one : ∀ n ∈ a, n < 256) (two : ∀ n ∈ b, n < 256)
    (same : a.map scalar = b.map scalar) : a = b := by
  induction a generalizing b with
  | nil => cases b <;> first | rfl | cases same
  | cons x a ih =>
    cases b with
    | nil => cases same
    | cons y b =>
      obtain ⟨hx, ha⟩ := List.forall_mem_cons.mp one
      obtain ⟨hy, hb⟩ := List.forall_mem_cons.mp two
      simp only [List.map_cons, List.cons.injEq] at same
      rw [scalar_inj (Nat.lt_trans hx (by decide)) (Nat.lt_trans hy (by decide)) same.1,
        ih ha hb same.2]

/-- The transcript values of a canonical value determine it. -/
theorem encode_inj (modulus : ctx.modulus = Field.modulus) {visibility : Visibility} {ty : Ty}
    (kind : hosted ty = Bool.true) {v u : ty.Denote} (fa : Admitted ctx ty v)
    (fb : Admitted ctx ty u) (same : encode visibility ty v = encode visibility ty u) :
    v = u := by
  unfold hosted at kind
  split at kind <;> try contradiction
  · simp only [Admitted, canonical_eq, modulus, decide_eq_true_eq] at fa fb
    simp only [encode, List.cons.injEq, and_true] at same
    exact scalar_inj fa fb same
  · simp only [encode, List.cons.injEq, and_true] at same
    cases v <;> cases u <;> first | rfl | exact absurd same (by decide)
  · simp only [Admitted, canonical_eq, modulus, Bool.and_eq_true, decide_eq_true_eq] at fa fb
    simp only [encode, List.cons.injEq, and_true] at same
    exact scalar_inj fa.2 fb.2 same
  · simp only [Admitted, canonical_eq, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
      decide_eq_true_eq] at fa fb
    have da : ValidDigest v := ⟨fa.1, fun n h => Nat.lt_succ_of_le (fa.2 n h)⟩
    have db : ValidDigest u := ⟨fb.1, fun n h => Nat.lt_succ_of_le (fb.2 n h)⟩
    cases visibility with
    | «private» => exact bytes_inj da.2 db.2 same
    | «public» =>
      simp only [encode, List.cons.injEq, and_true] at same
      exact digest_inj da db same.1 same.2

/-- The transcript wires of one ledger read. The compiler numbers the two limbs of a Bytes32
read, and names those of an argument by their position in the value. -/
def readWires (name : String) : Ty → List String
  | .bytes _ => ["%input__noctium_bytes_" ++ name ++ "_0", "%input__noctium_bytes_" ++ name ++ "_1"]
  | _ => ["%input_" ++ name]

/-- The transcript carries this value on the wires of a read. -/
structure Carried (ctx : EvalContext) (w : Witness) (name : String) (ty : Ty)
    (v : ty.Denote) : Prop where
  admitted : Admitted ctx ty v
  wires : (readWires name ty).map w.native = encode .«public» ty v

/-- The transcript of a read determines its typed value. -/
theorem carries_unique (modulus : ctx.modulus = Field.modulus) {name : String} {ty : Ty}
    (kind : hosted ty = Bool.true) {v u : ty.Denote}
    (a : Carried ctx w name ty v) (b : Carried ctx w name ty u) : v = u :=
  encode_inj modulus kind a.admitted b.admitted (a.wires.symm.trans b.wires)

def locateRead (steps : List Step) (name : String) : Ty → Option Found
  | .bytes 32 => do
    let hi := "%input__noctium_bytes_" ++ name ++ "_0"
    let lo := "%input__noctium_bytes_" ++ name ++ "_1"
    return ⟨.bytes (.reference hi) (.reference lo),
      [← ConfidentialTokenNative.width steps hi 8,
        ← ConfidentialTokenNative.width steps lo 248], []⟩
  | ty => locateInput steps name .«public» ty

/-- One ledger read: the transcript wires of a typed value and the rows that check them. -/
structure Read where
  name : String
  ty : Ty
  rep : Rep
  rows : List Step
  bits : List Operand

def readOf (steps : List Step) (name : String) (ty : Ty) : Option Read := do
  guard (hosted ty)
  let f ← locateRead steps name ty
  return ⟨name, ty, f.rep, f.rows, f.bits⟩

/-- The wires carry this value of a read. -/
structure Read.Has (r : Read) (ctx : EvalContext) (hash : Hash) (w : Witness)
    (u : r.ty.Denote) : Prop where
  carries : Carried ctx w r.name r.ty u
  is : r.rep.Is ctx w r.ty u
  rows : ∀ step ∈ r.rows, Holds ctx hash w step
  bits : ∀ a ∈ r.bits, a.read w.native = zero ∨ a.read w.native = one

private theorem littleEndian_small (n k : Nat) : ∀ b ∈ littleEndian n k, b < 256 := by
  induction k generalizing n with
  | zero => simp [littleEndian]
  | succ k ih => exact List.forall_mem_cons.mpr ⟨Nat.mod_lt _ (by decide), ih _⟩

private theorem readBytes_sound {name : String} {f : Found}
    (found : locateRead steps name (.bytes 32) = some f)
    (good : (∀ step ∈ steps, Holds ctx hash w step) ∨ ∃ v, Carried ctx w name (.bytes 32) v) :
    ∃ v, Carried ctx w name (.bytes 32) v ∧ f.rep.Is ctx w (.bytes 32) v ∧ f.Ok ctx hash w := by
  obtain ⟨a, one, found⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨b, two, eq⟩ := Option.bind_eq_some_iff.mp found
  cases eq
  obtain ⟨rfl, mem⟩ := width_mem one
  obtain ⟨rfl, mem'⟩ := width_mem two
  let hi := w.native ("%input__noctium_bytes_" ++ name ++ "_0")
  let lo := w.native ("%input__noctium_bytes_" ++ name ++ "_1")
  obtain ⟨v, valid, top, rest⟩ :
      ∃ v, ValidDigest v ∧ hi = scalar (high v) ∧ lo = scalar (low v) := by
    rcases good with all | ⟨v, carries⟩
    · have top : hi.val < 2 ^ 8 := all _ mem
      have rest : lo.val < 2 ^ 248 := all _ mem'
      obtain ⟨first, second⟩ := digest_limbs (lo := lo) (hi := hi) rest rfl
      refine ⟨_, ⟨by simp [littleEndian], fun b inside => ?_⟩, second, first⟩
      rcases List.mem_append.mp inside with h | h
      · exact littleEndian_small _ _ b h
      · rw [List.mem_singleton.mp h]; exact top
    · have admitted := carries.admitted
      simp only [Admitted, canonical_eq, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
        decide_eq_true_eq] at admitted
      have eqs := carries.wires
      simp only [readWires, encode, List.map_cons, List.map_nil, List.cons.injEq, and_true] at eqs
      exact ⟨v, ⟨admitted.1, fun b m => Nat.lt_succ_of_le (admitted.2 b m)⟩, eqs⟩
  obtain ⟨small, upper, _⟩ := ConfidentialTokenMintSeedCompleteness.unpack valid
  refine ⟨v, ⟨?_, ?_⟩, ⟨valid, top, rest⟩, ?_, by simp⟩
  · simp only [Admitted, canonical_eq, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
      decide_eq_true_eq]
    exact ⟨valid.1, fun b m => Nat.le_of_lt_succ (valid.2 b m)⟩
  · change [hi, lo] = _
    rw [top, rest]; rfl
  · refine List.forall_mem_cons.mpr ⟨?_, List.forall_mem_singleton.mpr ?_⟩
    · change hi.val < 2 ^ 8; rw [top]; exact upper
    · change lo.val < 2 ^ 248; rw [rest]; exact small

private theorem locateRead_sound (modulus : ctx.modulus = Field.modulus)
    (defined : ∀ step ∈ steps, Defines ctx w step) {name : String} {ty : Ty} {f : Found}
    (kind : hosted ty = Bool.true) (found : locateRead steps name ty = some f)
    (good : (∀ step ∈ steps, Holds ctx hash w step) ∨ ∃ v, Carried ctx w name ty v) :
    ∃ v, Carried ctx w name ty v ∧ f.rep.Is ctx w ty v ∧ f.Ok ctx hash w := by
  unfold hosted at kind
  split at kind <;> try contradiction
  case h_4 => exact readBytes_sound found good
  all_goals
    simp only [locateRead] at found
    obtain ⟨v, carries, rest⟩ := locateInput_sound (hash := hash) modulus defined found
      (good.imp id fun ⟨v, carries⟩ => ⟨v, carries.admitted, carries.wires⟩)
    exact ⟨v, ⟨carries.admitted, carries.wires⟩, rest⟩

theorem readOf_sound (modulus : ctx.modulus = Field.modulus)
    (defined : ∀ step ∈ steps, Defines ctx w step) {name : String} {ty : Ty} {r : Read}
    (found : readOf steps name ty = some r)
    (good : (∀ step ∈ steps, Holds ctx hash w step) ∨
      ∃ v, Carried ctx w name ty v) :
    ∃ rep rows bits, r = ⟨name, ty, rep, rows, bits⟩ ∧ hosted ty = Bool.true ∧
      ∃ u, r.Has ctx hash w u := by
  obtain ⟨_, kind, found⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨f, located, found⟩ := Option.bind_eq_some_iff.mp found
  cases found
  have kind : hosted ty = Bool.true := by simpa [guard] using kind
  obtain ⟨u, carries, is, fine⟩ := locateRead_sound (hash := hash) modulus defined kind located good
  exact ⟨_, _, _, rfl, kind, u, carries, is, fine.rows, fine.bits⟩

/-! ### Keys and stored values -/

/-- Located cells with the rows and flags that justify them. -/
structure Cells where
  tys : List Key := []
  cells : List SymCell := []
  rows : List Step := []
  bits : List Operand := []

/-- Every recorded row accepts, every recorded flag is a bit, and every part is readable. -/
structure Cells.Ok (k : Cells) (ctx : EvalContext) (hash : Hash) (w : Witness) : Prop where
  rows : ∀ step ∈ k.rows, Holds ctx hash w step
  bits : ∀ a ∈ k.bits, a.read w.native = zero ∨ a.read w.native = one
  fine : ∀ c ∈ k.cells, ∀ p ∈ c.parts, p.Fine w

/-- The nesting depth that the expression search covers. -/
def fuel : Nat := 64

def locateCell (steps : List Step) (Γ : Symbols) {ty : Ty} (e : Expr ty) : Option Cells := do
  let f ← locate steps fuel Γ e
  let c ← cellOf ty f.rep
  return ⟨[.scalar ty], [c], f.rows, f.bits⟩

theorem locateCell_sound (modulus : ctx.modulus = Field.modulus)
    (defined : ∀ step ∈ steps, Defines ctx w step) (bound : Bound ctx w Γ env) {ty : Ty}
    {e : Expr ty} {k : Cells} (found : locateCell steps Γ e = some k)
    (good : Good ctx hash w steps (e.eval ctx env)) :
    ∃ v c, e.eval ctx env = .ok v ∧ (evaluator% canonical) ctx ty v = Bool.true ∧
      k.tys = [.scalar ty] ∧ k.cells = [c] ∧ encodeValue ty (Value.pack ty v) = some (c.read w) ∧
      k.Ok ctx hash w := by
  obtain ⟨f, located, found⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨c, shown, found⟩ := Option.bind_eq_some_iff.mp found
  cases found
  obtain ⟨v, value, is, ok⟩ := locate_sound (hash := hash) modulus defined located bound good
  obtain ⟨enc, fine⟩ := cellOf_sound shown is
  exact ⟨v, c, value, is.canonical modulus, rfl, rfl, enc, ok.rows, ok.bits,
    List.forall_mem_singleton.mpr fine⟩

/-- A located number that an instruction carries under its own tag. -/
def locateWord (steps : List Step) (Γ : Symbols) {ty : Ty} (e : Expr ty) :
    Option (Operand × Cells) := do
  let f ← locate steps fuel Γ e
  let .field a := f.rep | none
  return (a, { rows := f.rows, bits := f.bits })

theorem locateWord_sound (modulus : ctx.modulus = Field.modulus)
    (defined : ∀ step ∈ steps, Defines ctx w step) (bound : Bound ctx w Γ env) {maximum : Nat}
    {e : Expr (.uint maximum)} {a : Operand} {k : Cells}
    (found : locateWord steps Γ e = some (a, k))
    (good : Good ctx hash w steps (e.eval ctx env)) :
    ∃ v : Nat, e.eval ctx env = .ok v ∧
      (evaluator% canonical) ctx (.uint maximum) v = Bool.true ∧
      (a.read w.native).val = v ∧ v ≤ maximum ∧ k.cells = [] ∧ k.Ok ctx hash w := by
  obtain ⟨⟨rep, rows, bits⟩, located, found⟩ := Option.bind_eq_some_iff.mp found
  dsimp only at found
  split at found <;> cases found
  obtain ⟨v, value, is, ok⟩ := locate_sound (hash := hash) modulus defined located bound good
  exact ⟨v, value, is.canonical modulus, is.1, is.2.2, rfl, ok.rows, ok.bits, by simp⟩

def locateKeys (steps : List Step) (Γ : Symbols) : List PathKey → Option Cells
  | [] => some {}
  | .mk _ e :: rest => do
    let k ← locateCell steps Γ e
    let ks ← locateKeys steps Γ rest
    return ⟨k.tys ++ ks.tys, k.cells ++ ks.cells, k.rows ++ ks.rows, k.bits ++ ks.bits⟩

theorem Cells.Ok.append {a b : Cells} (x : a.Ok ctx hash w) (y : b.Ok ctx hash w) :
    Cells.Ok ⟨a.tys ++ b.tys, a.cells ++ b.cells, a.rows ++ b.rows, a.bits ++ b.bits⟩
      ctx hash w :=
  ⟨fun _ m => (List.mem_append.mp m).elim (x.rows _) (y.rows _),
    fun _ m => (List.mem_append.mp m).elim (x.bits _) (y.bits _),
    fun _ m => (List.mem_append.mp m).elim (x.fine _) (y.fine _)⟩

theorem path_cons {ty : Ty} (e : Expr ty) (rest : List PathKey) :
    (evaluator% evaluatePath) ctx env (.mk ty e :: rest) = e.eval ctx env >>= fun v =>
      if (evaluator% canonical) ctx ty v then
        (evaluator% evaluatePath) ctx env rest >>= fun vs => .ok (Value.pack ty v :: vs)
      else .error "noncanonical nested map key" := by
  unfold_evaluator evaluatePath
  rw [List.mapM_cons]
  dsimp only
  cases value : e.eval ctx env with
  | error _ => rfl
  | ok v =>
    simp only [bind, Except.bind]
    cases good : (evaluator% canonical) ctx ty v <;> simp <;> rfl

/-- A nonempty path has a key. -/
theorem path_some (head : PathKey) (rest : List PathKey) : ¬ Keys ctx env (head :: rest) [] := by
  obtain ⟨ty, e⟩ := head
  intro path
  replace path : (evaluator% evaluatePath) ctx env (.mk ty e :: rest) = .ok [] := path
  rw [path_cons] at path
  cases value : e.eval ctx env with
  | error _ => rw [value] at path; cases path
  | ok v =>
    simp only [value, bind, Except.bind] at path
    split at path
    · split at path <;> cases path
    · cases path

/-- A located path has the same keys in the source and on the wires. -/
theorem locateKeys_sound (modulus : ctx.modulus = Field.modulus)
    (defined : ∀ step ∈ steps, Defines ctx w step) (bound : Bound ctx w Γ env)
    {keys : List PathKey} {k : Cells} (found : locateKeys steps Γ keys = some k)
    (good : Good ctx hash w steps ((evaluator% evaluatePath) ctx env keys)) :
    ∃ ks, Keys ctx env keys ks ∧ encodeKeys k.tys ks = some (k.cells.map (·.read w)) ∧
      k.Ok ctx hash w := by
  induction keys generalizing k with
  | nil => cases found; exact ⟨[], rfl, rfl, by simp, by simp, by simp⟩
  | cons head rest ih =>
    obtain ⟨ty, e⟩ := head
    obtain ⟨a, one, found⟩ := Option.bind_eq_some_iff.mp found
    obtain ⟨b, two, found⟩ := Option.bind_eq_some_iff.mp found
    cases found
    rw [path_cons] at good
    obtain ⟨v, c, value, canon, tys, cells, enc, ok⟩ :=
      locateCell_sound (hash := hash) modulus defined bound one (good.imp id fun h =>
        ⟨h.1, by
          obtain ⟨_, _, ran⟩ := h
          cases value : e.eval ctx env with
          | error _ => rw [value] at ran; cases ran
          | ok v => exact ⟨v, rfl⟩⟩)
    obtain ⟨ks, path, more, fine⟩ := ih two (good.imp id fun h => ⟨h.1, by
      obtain ⟨_, _, ran⟩ := h
      simp only [value, canon, bind, Except.bind, ite_true] at ran
      cases rest_ : (evaluator% evaluatePath) ctx env rest with
      | error _ => rw [rest_] at ran; cases ran
      | ok vs => exact ⟨vs, rfl⟩⟩)
    refine ⟨Value.pack ty v :: ks, ?_, ?_, ok.append fine⟩
    · change (evaluator% evaluatePath) ctx env _ = _
      rw [path_cons]
      simp only [value, canon, show (evaluator% evaluatePath) ctx env rest = _ from path, bind,
        Except.bind, ite_true]
    · rw [tys, cells]
      simp only [List.singleton_append, encodeKeys, encodeKey, enc, more, List.map_cons,
        Option.bind_some, Option.map_some]

/-! ### Records -/

/-- Located record fields, joined into one cell. -/
structure Joined where
  tys : List Ty := []
  whole : SymCell := ⟨[], []⟩
  rows : List Step := []
  bits : List Operand := []

/-- A stored value of these fields. -/
def Joined.value (j : Joined) : Cells := ⟨[], [j.whole], j.rows, j.bits⟩

def locateFields (steps : List Step) (Γ : Symbols) : List LedgerFieldExpr → Option Joined
  | [] => some {}
  | .mk ty e :: rest => do
    let f ← locate steps fuel Γ e
    let c ← cellOf ty f.rep
    let j ← locateFields steps Γ rest
    return ⟨ty :: j.tys, ⟨c.tags ++ j.whole.tags, c.parts ++ j.whole.parts⟩, f.rows ++ j.rows,
      f.bits ++ j.bits⟩

/-- Located fields have the same values in the source and on the wires. -/
theorem locateFields_sound (modulus : ctx.modulus = Field.modulus)
    (defined : ∀ step ∈ steps, Defines ctx w step) (bound : Bound ctx w Γ env)
    {values : List LedgerFieldExpr} {j : Joined} (found : locateFields steps Γ values = some j)
    (good : (∀ step ∈ steps, Holds ctx hash w step) ∨
      Coordinates ctx ∧ ∃ vs, Fields ctx env values vs) :
    ∃ vs, Fields ctx env values vs ∧ j.tys = values.map (·.ty) ∧
      encodeFields j.tys vs = some (j.whole.read w) ∧
      j.value.Ok ctx hash w := by
  induction values generalizing j with
  | nil => cases found; exact ⟨[], rfl, rfl, rfl, by simp [Joined.value],
      by simp [Joined.value], by simp [Joined.value]⟩
  | cons head rest ih =>
    obtain ⟨ty, e⟩ := head
    obtain ⟨g, located, found⟩ := Option.bind_eq_some_iff.mp found
    obtain ⟨c, shown, found⟩ := Option.bind_eq_some_iff.mp found
    obtain ⟨k, others, found⟩ := Option.bind_eq_some_iff.mp found
    cases found
    unfold Fields at good
    rw [List.mapM_cons, field_eval] at good
    obtain ⟨v, value, is, ok⟩ := locate_sound (hash := hash) modulus defined located bound
      (good.imp id fun h => ⟨h.1, by
        obtain ⟨_, _, ran⟩ := h
        cases value : e.eval ctx env with
        | error _ => rw [value] at ran; cases ran
        | ok v => exact ⟨v, rfl⟩⟩)
    have canon := is.canonical modulus
    obtain ⟨enc, fine⟩ := cellOf_sound shown is
    obtain ⟨vs, path, tys, more, tail⟩ := ih others (good.imp id fun h => ⟨h.1, by
      obtain ⟨_, _, ran⟩ := h
      simp only [value, canon, bind, Except.bind, ite_true] at ran
      cases rest_ : rest.mapM ((evaluator% evalLedgerField) ctx env) with
      | error _ => rw [rest_] at ran; cases ran
      | ok vs => exact ⟨vs, rest_⟩⟩)
    refine ⟨Value.pack ty v :: vs, ?_, by rw [tys]; rfl, ?_, ?_⟩
    · unfold Fields
      rw [List.mapM_cons, field_eval, show rest.mapM _ = _ from path]
      simp only [value, canon, bind, Except.bind, ite_true]
      rfl
    · simp only [encodeFields, enc, more, Option.bind_some, Option.map_some, SymCell.read,
        List.map_append]
    · exact ⟨fun _ m => (List.mem_append.mp m).elim (ok.rows _) (tail.rows _),
        fun _ m => (List.mem_append.mp m).elim (ok.bits _) (tail.bits _),
        List.forall_mem_singleton.mpr fun p m => (List.mem_append.mp m).elim (fine p)
          (tail.fine _ (List.mem_singleton.mpr rfl) p)⟩

/-- A path of scalar keys that ends in a record key. -/
def locateEntry (steps : List Step) (Γ : Symbols) (keys : List PathKey)
    (values : List LedgerFieldExpr) : Option Cells := do
  let k ← locateKeys steps Γ keys
  let j ← locateFields steps Γ values
  return ⟨k.tys ++ [.record j.tys], k.cells ++ [j.whole], k.rows ++ j.rows,
    k.bits ++ j.bits⟩

private theorem encodeKeys_snoc {tys : List Key} {ty : Key} {vs : List Value} {v : Value}
    {cs : List Cell} {c : Cell} (front : encodeKeys tys vs = some cs)
    (last : encodeKey ty v = some c) : encodeKeys (tys ++ [ty]) (vs ++ [v]) = some (cs ++ [c]) := by
  induction vs generalizing tys cs with
  | nil =>
    cases tys <;> cases front
    simp only [List.nil_append, encodeKeys, last, Option.bind_some, Option.map_some]
  | cons u vs ih =>
    obtain ⟨_, _, _, _, rfl, rfl, one, two⟩ := encodeKeys_cons front
    simp only [List.cons_append, encodeKeys, one, ih two, Option.bind_some, Option.map_some]

theorem locateEntry_sound (modulus : ctx.modulus = Field.modulus)
    (defined : ∀ step ∈ steps, Defines ctx w step) (bound : Bound ctx w Γ env)
    {keys : List PathKey} {values : List LedgerFieldExpr} {k : Cells}
    (found : locateEntry steps Γ keys values = some k)
    (good : (∀ step ∈ steps, Holds ctx hash w step) ∨
      Coordinates ctx ∧ ∃ parents last, Entry ctx env keys values parents last) :
    ∃ parents last, Entry ctx env keys values parents last ∧
      encodeKeys k.tys (parents ++ [last]) = some (k.cells.map (·.read w)) ∧ k.Ok ctx hash w := by
  obtain ⟨a, one, found⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨j, two, found⟩ := Option.bind_eq_some_iff.mp found
  cases found
  obtain ⟨parents, path, front, ok⟩ := locateKeys_sound (hash := hash) modulus defined bound one
    (good.imp id fun ⟨law, _, _, entry_⟩ => ⟨law, _, entry_.path⟩)
  obtain ⟨vs, fields, tys, enc, fine⟩ := locateFields_sound (hash := hash) modulus defined bound
    two (good.imp id fun ⟨law, _, _, entry_⟩ => ⟨law, record_fields entry_.last⟩)
  obtain ⟨kept, last, back⟩ := record_key fields (tys ▸ enc)
  have both := ok.append fine
  refine ⟨parents, _, ⟨path, last⟩, ?_, both.rows, both.bits, both.fine⟩
  rw [List.map_append]
  refine encodeKeys_snoc front ?_
  simp only [encodeKey, back, Option.bind_some, enc]

/-! ### Event payloads -/

def emptyLiteral {ty : Ty} : Expr ty → _root_.Bool
  | .bytesLiteral _ values => values.isEmpty
  | _ => Bool.false

private theorem empty_eval {n : Nat} {e : Expr (.bytes n)} (literal : emptyLiteral e = Bool.true)
    (none_ : n = 0) : e.eval ctx env = .ok [] := by
  cases e <;> try contradiction
  rename_i values
  cases List.isEmpty_iff.mp literal
  subst none_
  simp [Expr.eval, pure, Except.pure]

/-- An empty payload is a literal. Any other payload is one 32-byte value. -/
def locatePayload (steps : List Step) (Γ : Symbols) (n : Nat) (e : Expr (.bytes n)) :
    Option Cells :=
  if n = 32 then locateCell steps Γ e
  else if n = 0 ∧ emptyLiteral e then some { cells := [⟨[scalar 0], []⟩] }
  else none

theorem locatePayload_sound (modulus : ctx.modulus = Field.modulus)
    (defined : ∀ step ∈ steps, Defines ctx w step) (bound : Bound ctx w Γ env) {n : Nat}
    {e : Expr (.bytes n)} {k : Cells} (found : locatePayload steps Γ n e = some k)
    (good : Good ctx hash w steps (e.eval ctx env)) :
    ∃ bs c, e.eval ctx env = .ok bs ∧ k.cells = [c] ∧
      c.read w = ⟨[scalar n], byteLimbs bs⟩ ∧ k.Ok ctx hash w := by
  unfold locatePayload at found
  split at found
  · rename_i size
    subst size
    obtain ⟨v, c, value, _, _, cells, enc, ok⟩ :=
      locateCell_sound (hash := hash) modulus defined bound found good
    refine ⟨v, c, value, cells, ?_, ok⟩
    simp only [Value.pack, encodeValue] at enc
    rw [Option.ite_none_right_eq_some] at enc
    obtain ⟨⟨long, _⟩, enc⟩ := enc
    rw [← Option.some.inj enc]
    have parts : List.range ((v.length + 30) / 31) = [0, 1] := by rw [long]; rfl
    have last : (v.drop 31).take 31 = [v[31]'(by omega)] := by
      rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_nil_of_le (by omega)]
      rfl
    simp [byteLimbs, parts, last, high, low, NativeRelationJson.littleEndianValue,
      List.getElem?_eq_getElem (show 31 < v.length by omega)]
  · rw [Option.ite_none_right_eq_some] at found
    obtain ⟨⟨size, literal⟩, found⟩ := found
    cases found
    refine ⟨[], _, empty_eval literal size, rfl, ?_, by simp, by simp, by simp⟩
    rw [size]
    rfl

end Noctium.EffectCall
