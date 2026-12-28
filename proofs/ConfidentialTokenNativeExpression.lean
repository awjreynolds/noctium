import proofs.ConfidentialTokenNativeSteps
import proofs.ConfidentialTokenMintBalanceConstruction

/-! Locate the wires that hold a source expression.

`locate` walks a source expression and looks up the row that computes each
subexpression. It returns the wires that hold the result and the rows that had
to accept for the evaluation to succeed. Wire names come from the decoded rows.
`locate_sound` covers both directions with one statement. The hypothesis is that
the functional rows are computed, and either every row accepts or the source
evaluation succeeds. The conclusion gives the evaluation, the wire values and
the acceptance of each recorded row. -/
namespace OpenZeppelinPort.ConfidentialTokenNative

open Noctium Verification NativeRelation NativeRelationJson
open ConfidentialTokenMintRelation (Row Atom)
open ConfidentialTokenMintNativeMeaning (Witness ValidPoint ValidDigest littleEndian preimage)
open ConfidentialTokenMintCreditCompleteness (high low)

inductive Rep where
  | field (a : Operand)
  | bytes (hi lo : Operand)
  | exponent (k : String)
  | point (p : String)
  deriving Repr, DecidableEq

/-- The value of a typed source expression, as its wires carry it. -/
def Rep.Is (ctx : EvalContext) (w : Witness) : Rep → (ty : Ty) → ty.Denote → Prop
  | .field a, .native, v => (a.read w.native).val = v
  | .field a, .bool, v => a.read w.native = bit v
  | .field a, .uint maximum, v =>
    (a.read w.native).val = v ∧ maximum ≤ ScalarPolicy.maxUint ∧ v ≤ maximum
  | .bytes hi lo, .bytes 32, v =>
    ValidDigest v ∧ hi.read w.native = scalar (high v) ∧ lo.read w.native = scalar (low v)
  | .exponent k, .jubjubScalar, v => (w.exponent k).val = v
  | .point p, .jubjubPoint, v => w.point p = v ∧ ValidPoint ctx v
  | _, _, _ => False

abbrev Symbols := List (String × (Ty × Rep))

/-- Rows that accept whenever the expression evaluates, and operands that hold a
Boolean. Both justify constraints that are more than an output definition. -/
structure Found where
  rep : Rep
  rows : List Step := []
  bits : List Operand := []

/-- The output wire of the first row of the given form. -/
def wire (steps : List Step) (form : String → Step) : Option String :=
  steps.findSome? fun s => (outNames s).find? fun n => s = form n

def wires (steps : List Step) (form : String → String → Step) : Option (String × String) :=
  steps.findSome? fun s => match outNames s with
    | [x, y] => if s = form x y then some (x, y) else none
    | _ => none

private def digestOf (steps : List Step) (alignment : List Atom) (inputs : List Operand)
    (rows : List Step) : Option Found := do
  let d ← wire steps fun d => row (.persistentHash alignment inputs d)
  let (lo, hi) ← wires steps fun lo hi => row (.bytesIntoNatives d lo hi)
  return ⟨.bytes (.reference hi) (.reference lo),
    row (.persistentHash alignment inputs d) :: row (.bytesIntoNatives d lo hi) :: rows, []⟩

/-- The operands, rows and flags of a list of located addresses. -/
def joined : List Found → Option (List Operand × List Step × List Operand)
  | [] => some ([], [], [])
  | f :: rest => do
    let .bytes hi lo := f.rep | none
    let (inputs, rows, bits) ← joined rest
    return (hi :: lo :: inputs, f.rows ++ rows, f.bits ++ bits)

/-- The rows of a Boolean conjunction. Each operand selects a Bool constant, and the product
of the two selections is encoded as a field. -/
def conjunction (steps : List Step) (a b : Operand) : Option String := do
  let yes ← wire steps fun d => instr (.add (.immediate one) (.immediate zero) d)
  let no ← wire steps fun d => instr (.add (.immediate zero) (.immediate zero) d)
  let left ← wire steps fun d => instr (.select a (.reference yes) (.reference no) d)
  let right ← wire steps fun d => instr (.select b (.reference yes) (.reference no) d)
  let both ← wire steps fun d => instr (.mul (.reference left) (.reference right) d)
  wire steps fun d => instr (.add (.reference both) (.immediate zero) d)

private def inverted (steps : List Step) (a : Operand) : Option (String × Operand) := do
  let d ← wire steps fun d => instr (.select a (.immediate zero) (.immediate one) d)
  return (d, a)

private def typedGate (steps : List Step) (exclusive : _root_.Bool) (a b : Operand) :
    Option (String × Operand) := do
  let yes ← wire steps fun d => instr (.add (.immediate one) (.immediate zero) d)
  let no ← wire steps fun d => instr (.add (.immediate zero) (.immediate zero) d)
  let l ← wire steps fun d => instr (.select a (.reference yes) (.reference no) d)
  let r ← wire steps fun d => instr (.select b (.reference yes) (.reference no) d)
  let gate : Option (String × Operand) := if exclusive then do
      let eq ← wire steps fun d => instr (.testEq (.reference l) (.reference r) d)
      inverted steps (.reference eq)
    else do
      let d ← wire steps fun d => instr (.select (.reference l) (.immediate one) (.reference r) d)
      pure (d, Operand.reference l)
  let (result, flag) ← gate
  let dst ← wire steps fun d => instr (.add (.reference result) (.immediate zero) d)
  return (dst, flag)

private def literalTrue : Expr .bool → _root_.Bool
  | .bool Bool.true => Bool.true
  | _ => Bool.false

private def exclusiveGate (steps : List Step) (left right : Expr .bool) (a b : Operand) :
    Option (String × Operand) :=
  if literalTrue left ∧ a = .immediate one then inverted steps b
  else if literalTrue right ∧ b = .immediate one then inverted steps a
  else typedGate steps Bool.true a b

/-- The asserted comparisons of an operand with a literal. A repeated check has its own output. -/
def comparisons (steps : List Step) (a : Operand) (limit width : Nat) : List Step :=
  steps.filterMap fun s => (outNames s).findSome? fun d =>
    let checked := instr (.assert (.reference d))
    if s = instr (.lessThan a (.immediate (scalar limit)) width d) ∧ checked ∈ steps then
      some checked
    else none

/-- The rows that hold an operand to a maximum. A maximum that does not fill its bit width
needs a comparison with the next number as well. -/
def limitRows (steps : List Step) (maximum : Nat) (a : Operand) : Option (List Step) := do
  let width := Nat.log2 maximum + 1
  let range := instr (.bits a width)
  guard (range ∈ steps)
  if maximum + 1 = 2 ^ width then return [range]
  guard (maximum + 1 < 2 ^ width)
  let checks := comparisons steps a (maximum + 1) width
  guard (checks ≠ [])
  return range :: checks

/-- The operand that holds a sum. The compiler emits no row when a summand is literally zero. -/
def sumOf (steps : List Step) (a b : Operand) : Option Operand :=
  match wire steps fun d => instr (.add a b d) with
  | some d => some (.reference d)
  | none =>
    if a = .immediate zero then some b else if b = .immediate zero then some a else none

/-- The operand that holds a selection. Equal alternatives need no row. -/
def chosen (steps : List Step) (g a b : Operand) : Option Operand :=
  match wire steps fun d => instr (.select g a b d) with
  | some d => some (.reference d)
  | none => if a = b then some a else none

/-- Decode a point, then compare its coordinates with the operands. -/
def pointRows (a b : Operand) (d x y : String) : List Step :=
  [row (.fromCoordinates a b d), row (.intoCoordinates d x y), instr (.equal a (.reference x)),
    instr (.equal b (.reference y))]

def locate (steps : List Step) : Nat → Symbols → {ty : Ty} → Expr ty → Option Found
  | 0, _, _, _ => none
  | fuel + 1, Γ, ty, e => match ty, e with
    | _, .native n => do
      guard (n < Field.modulus)
      return ⟨.field (.immediate (scalar n)), [], []⟩
    | _, .bool b => return ⟨.field (.immediate (bit b)), [], []⟩
    | _, .uint maximum n => do
      guard (maximum ≤ ScalarPolicy.maxUint ∧ n ≤ maximum)
      return ⟨.field (.immediate (scalar n)), [], []⟩
    | _, .bytes32Literal values => do
      guard (values.length == 32 && values.all (· ≤ 255))
      return ⟨.bytes (.immediate (scalar (high values))) (.immediate (scalar (low values))),
        [], []⟩
    | ty, .ref name => do
      let (found, rep) ← Γ.lookup name
      guard (found = ty)
      return ⟨rep, [], []⟩
    | _, .disclose _ value => locate steps fuel Γ value
    | _, .letE (source := source) name value body => do
      let v ← locate steps fuel Γ value
      let b ← locate steps fuel ((name, (source, v.rep)) :: Γ) body
      return ⟨b.rep, v.rows ++ b.rows, v.bits ++ b.bits⟩
    | _, .bytesField (length := 32) value index => do
      let v ← locate steps fuel Γ value
      let .bytes hi lo := v.rep | none
      match index with
      | 0 => return { v with rep := .field hi }
      | 1 => return { v with rep := .field lo }
      | _ => none
    | _, .cast (source := .native) .native value => locate steps fuel Γ value
    | _, .cast (source := .uint _) .native value => locate steps fuel Γ value
    | _, .cast (source := .uint n) (.uint m) value => do
      guard (m ≤ ScalarPolicy.maxUint)
      let v ← locate steps fuel Γ value
      let .field a := v.rep | none
      let rows ← if n ≤ m then some ((limitRows steps m a).getD []) else limitRows steps m a
      return { v with rows := rows ++ v.rows }
    | _, .cast (source := .native) (.uint m) value => do
      guard (m ≤ ScalarPolicy.maxUint)
      let v ← locate steps fuel Γ value
      let .field a := v.rep | none
      return { v with rows := (← limitRows steps m a) ++ v.rows }
    | _, .assertE condition body => do
      let c ← locate steps fuel Γ condition
      let .field g := c.rep | none
      let row := instr (.assert g)
      guard (g = .immediate one ∨ row ∈ steps)
      let b ← locate steps fuel Γ body
      return ⟨b.rep, row :: (c.rows ++ b.rows), g :: (c.bits ++ b.bits)⟩
    | _, .jubjubScalarFromNative value => do
      let v ← locate steps fuel Γ value
      let .field a := v.rep | none
      return { v with rep := .exponent (← wire steps fun d => row (.scalarFromNative a d)) }
    | _, .jubjubScalarToNative value => do
      let v ← locate steps fuel Γ value
      let .exponent k := v.rep | none
      return { v with rep := .field (.reference (← wire steps fun d => row (.encode k d))) }
    | _, .jubjubMulGenerator scalar => do
      let v ← locate steps fuel Γ scalar
      let .exponent k := v.rep | none
      let d ← wire steps fun d => row (.mulGenerator k d)
      return ⟨.point d, row (.mulGenerator k d) :: v.rows, v.bits⟩
    | _, .jubjubMul point scalar => do
      let p ← locate steps fuel Γ point
      let s ← locate steps fuel Γ scalar
      let .point a := p.rep | none
      let .exponent k := s.rep | none
      let d ← wire steps fun d => row (.pointMul a k d)
      return ⟨.point d, row (.pointMul a k d) :: (p.rows ++ s.rows), p.bits ++ s.bits⟩
    | _, .jubjubAdd left right => do
      let p ← locate steps fuel Γ left
      let q ← locate steps fuel Γ right
      let .point a := p.rep | none
      let .point b := q.rep | none
      let d ← wire steps fun d => row (.pointAdd a b d)
      return ⟨.point d, row (.pointAdd a b d) :: (p.rows ++ q.rows), p.bits ++ q.bits⟩
    | _, .jubjubNeg point => do
      let p ← locate steps fuel Γ point
      let .point a := p.rep | none
      let d ← wire steps fun d => .base (.pointNeg a d)
      return ⟨.point d, .base (.pointNeg a d) :: p.rows, p.bits⟩
    | _, .jubjubFromCoordinates x y => do
      let p ← locate steps fuel Γ x
      let q ← locate steps fuel Γ y
      let .field a := p.rep | none
      let .field b := q.rep | none
      let d ← wire steps fun d => row (.fromCoordinates a b d)
      let (u, v) ← wires steps fun u v => row (.intoCoordinates d u v)
      return ⟨.point d, pointRows a b d u v ++ (p.rows ++ q.rows), p.bits ++ q.bits⟩
    | _, .jubjubCoordinate point index => do
      let p ← locate steps fuel Γ point
      let .point a := p.rep | none
      let (x, y) ← wires steps fun x y => row (.intoCoordinates a x y)
      let rows := row (.intoCoordinates a x y) :: p.rows
      match index with
      | 0 => return ⟨.field (.reference x), rows, p.bits⟩
      | 1 => return ⟨.field (.reference y), rows, p.bits⟩
      | _ => none
    | _, .persistentHash32 value => do
      let v ← locate steps fuel Γ value
      let .bytes hi lo := v.rep | none
      let d ← digestOf steps [.bytes32] [hi, lo] v.rows
      return { d with bits := v.bits }
    | _, .persistentHashVector32 values => do
      guard (1 ≤ values.length ∧ values.length ≤ 32)
      let (inputs, rows, bits) ← joined (← values.mapM (locate steps fuel Γ))
      let r ← digestOf steps (List.replicate values.length .bytes32) inputs rows
      return { r with bits := bits }
    | _, .persistentHashNative value => do
      let v ← locate steps fuel Γ value
      let .field a := v.rep | none
      let r ← digestOf steps [.field] [a] v.rows
      return { r with bits := v.bits }
    | _, .persistentHashNativeVector [first, second] => do
      let v ← locate steps fuel Γ first
      let u ← locate steps fuel Γ second
      let .field a := v.rep | none
      let .field b := u.rep | none
      let r ← digestOf steps [.field, .field] [a, b] (v.rows ++ u.rows)
      return { r with bits := v.bits ++ u.bits }
    | _, .toBytes32 (source := .native) value => do
      let v ← locate steps fuel Γ value
      let .field (.reference a) := v.rep | none
      let d ← wire steps fun d => .base (.toBytes a d)
      let (lo, hi) ← wires steps fun lo hi => row (.bytesIntoNatives d lo hi)
      return ⟨.bytes (.reference hi) (.reference lo), row (.bytesIntoNatives d lo hi) :: v.rows,
        v.bits⟩
    | _, .add left right => do
      let v ← locate steps fuel Γ left
      let u ← locate steps fuel Γ right
      let .field a := v.rep | none
      let .field b := u.rep | none
      return ⟨.field (← sumOf steps a b), v.rows ++ u.rows, v.bits ++ u.bits⟩
    | _, .uadd (m := m) (n := n) left right => do
      guard (m + n ≤ ScalarPolicy.maxUint)
      let v ← locate steps fuel Γ left
      let u ← locate steps fuel Γ right
      let .field a := v.rep | none
      let .field b := u.rep | none
      let c ← sumOf steps a b
      return ⟨.field c, (limitRows steps (m + n) c).getD [] ++ (v.rows ++ u.rows),
        v.bits ++ u.bits⟩
    | _, .usub (m := m) (n := n) left right => do
      let v ← locate steps fuel Γ left
      let u ← locate steps fuel Γ right
      let .field a := v.rep | none
      let .field b := u.rep | none
      let k := Nat.log2 (m + 1)
      guard (m + 1 = 2 ^ k ∧ m + 1 + n ≤ Field.modulus)
      let neg ← wire steps fun d => instr (.neg b d)
      let d ← wire steps fun d => instr (.add a (.reference neg) d)
      guard (instr (.bits (.reference d) k) ∈ steps)
      return ⟨.field (.reference d), instr (.bits (.reference d) k) :: (v.rows ++ u.rows),
        v.bits ++ u.bits⟩
    | _, .eq left right => do
      let v ← locate steps fuel Γ left
      let u ← locate steps fuel Γ right
      match v.rep, u.rep with
      | .field a, .field b =>
        let d ← wire steps fun d => instr (.testEq a b d)
        return ⟨.field (.reference d), v.rows ++ u.rows, .reference d :: (v.bits ++ u.bits)⟩
      | .point a, .point b =>
        let d ← wire steps fun d => .base (.pointTest a b d)
        return ⟨.field (.reference d), .base (.pointTest a b d) :: (v.rows ++ u.rows),
          .reference d :: (v.bits ++ u.bits)⟩
      | _, _ => none
    | _, .ult (m := m) (n := n) left right => do
      let v ← locate steps fuel Γ left
      let u ← locate steps fuel Γ right
      let .field a := v.rep | none
      let .field b := u.rep | none
      let width := Nat.log2 (max m n) + 1
      guard (within steps a width && within steps b width)
      let d ← wire steps fun d => instr (.lessThan a b width d)
      return ⟨.field (.reference d), v.rows ++ u.rows, .reference d :: (v.bits ++ u.bits)⟩
    | _, .boolXor left right => do
      let v ← locate steps fuel Γ left
      let u ← locate steps fuel Γ right
      let .field a := v.rep | none
      let .field b := u.rep | none
      let (d, flag) ← exclusiveGate steps left right a b
      return ⟨.field (.reference d), v.rows ++ u.rows,
        .reference d :: flag :: a :: b :: (v.bits ++ u.bits)⟩
    | _, .boolOr left right => do
      let v ← locate steps fuel Γ left
      let u ← locate steps fuel Γ right
      let .field a := v.rep | none
      let .field b := u.rep | none
      let (d, flag) ← typedGate steps Bool.false a b
      return ⟨.field (.reference d), v.rows ++ u.rows,
        .reference d :: flag :: a :: b :: (v.bits ++ u.bits)⟩
    | _, .boolAnd left right => do
      let v ← locate steps fuel Γ left
      let u ← locate steps fuel Γ right
      let .field a := v.rep | none
      let .field b := u.rep | none
      let d ← conjunction steps a b
      return ⟨.field (.reference d), v.rows ++ u.rows,
        .reference d :: a :: b :: (v.bits ++ u.bits)⟩
    | _, .select condition yes no => do
      let c ← locate steps fuel Γ condition
      let v ← locate steps fuel Γ yes
      let u ← locate steps fuel Γ no
      let .field g := c.rep | none
      let .field a := v.rep | none
      let .field b := u.rep | none
      return ⟨.field (← chosen steps g a b), c.rows ++ v.rows ++ u.rows,
        g :: (c.bits ++ v.bits ++ u.bits)⟩
    | _, _ => none

variable {ctx : EvalContext} {hash : Hash} {w : Witness} {steps : List Step}
  {Γ : Symbols} {env : EvalEnv} {ty : Ty}

/-- Each located name is bound in the source environment to the value its wires hold. -/
def Bound (ctx : EvalContext) (w : Witness) (Γ : Symbols) (env : EvalEnv) : Prop :=
  ∀ name ty rep, Γ.lookup name = some (ty, rep) →
    ∃ v, env.lookup name = some (Value.pack ty v) ∧ rep.Is ctx w ty v

structure Found.Ok (ctx : EvalContext) (hash : Hash) (w : Witness) (f : Found) : Prop where
  rows : ∀ step ∈ f.rows, Holds ctx hash w step
  bits : ∀ a ∈ f.bits, a.read w.native = zero ∨ a.read w.native = one

theorem Found.Ok.append {f g : Found} {rep : Rep} (a : f.Ok ctx hash w) (b : g.Ok ctx hash w) :
    Found.Ok ctx hash w ⟨rep, f.rows ++ g.rows, f.bits ++ g.bits⟩ :=
  ⟨fun _ m => (List.mem_append.mp m).elim (a.rows _) (b.rows _),
    fun _ m => (List.mem_append.mp m).elim (a.bits _) (b.bits _)⟩

theorem Found.Ok.cons {f : Found} {rep : Rep} {step : Step} (a : f.Ok ctx hash w)
    (b : Holds ctx hash w step) : Found.Ok ctx hash w ⟨rep, step :: f.rows, f.bits⟩ :=
  ⟨List.forall_mem_cons.mpr ⟨b, a.rows⟩, a.bits⟩

theorem wire_mem {form : String → Step} {d : String} (h : wire steps form = some d) :
    form d ∈ steps := by
  obtain ⟨s, mem, found⟩ := List.exists_of_findSome?_eq_some h
  have := List.find?_some found
  simp only [decide_eq_true_eq] at this
  exact this ▸ mem

theorem wires_mem {form : String → String → Step} {x y : String}
    (h : wires steps form = some (x, y)) : form x y ∈ steps := by
  obtain ⟨s, mem, found⟩ := List.exists_of_findSome?_eq_some h
  split at found <;> try contradiction
  split at found <;> try contradiction
  cases found
  rename_i eq
  exact eq ▸ mem

private theorem bind_ok {α β : Type} {x : Except String α} {g : α → Except String β} {b : β}
    (h : (x >>= g) = .ok b) : ∃ a, x = .ok a ∧ g a = .ok b := by
  cases x with
  | error _ => cases h
  | ok a => exact ⟨a, rfl, h⟩

private theorem bind_some {α β : Type} {x : Option α} {g : α → Option β} {b : β}
    (h : (x >>= g) = some b) : ∃ a, x = some a ∧ g a = some b :=
  Option.bind_eq_some_iff.mp h

/-- Decoding affine coordinates returns the point with those coordinates. The native
row fixes its output to them. The source takes whatever the oracle returns. -/
def Coordinates (ctx : EvalContext) : Prop :=
  ∀ {x y p}, ctx.jubjub.fromCoordinates x y = .ok p → p = (x, y)

/-- Either every row accepts or the source evaluation succeeds. -/
def Good (ctx : EvalContext) (hash : Hash) (w : Witness) (steps : List Step)
    {α : Type} (r : Except String α) : Prop :=
  (∀ step ∈ steps, Holds ctx hash w step) ∨ (Coordinates ctx ∧ ∃ v, r = .ok v)

private theorem Good.bind {α β : Type} {r : Except String α} {g : α → Except String β}
    (h : Good ctx hash w steps (r >>= g)) : Good ctx hash w steps r :=
  h.imp id fun ⟨law, _, eq⟩ => let ⟨a, ok, _⟩ := bind_ok eq; ⟨law, a, ok⟩

private theorem Good.after {α β : Type} {r : Except String α} {g : α → Except String β} {a : α}
    (h : Good ctx hash w steps (r >>= g)) (ok : r = .ok a) : Good ctx hash w steps (g a) := by
  rwa [ok] at h

private theorem then_ok {α β : Type} {r : Except String α} {g : α → Except String β} {a : α}
    {b : β} (ok : r = .ok a) (h : g a = .ok b) : (r >>= g) = .ok b := by rw [ok]; exact h

private theorem point_ok (modulus : ctx.modulus = Field.modulus) (p v : Nat × Nat) :
    (mint_semantics_helper% checkedJubjubPoint) ctx p = .ok v ↔ p = v ∧ ValidPoint ctx p := by
  mint_unfold_semantics checkedJubjubPoint
  unfold ValidPoint
  by_cases h : p.1 < Field.modulus ∧ p.2 < Field.modulus
  · cases e : ctx.jubjub.pointValid p <;>
      simp [modulus, h, Bind.bind, Except.bind, pure, Except.pure, Nat.not_le.mpr h.1,
        Nat.not_le.mpr h.2]
  · have : (decide (p.1 ≥ ctx.modulus) || decide (p.2 ≥ ctx.modulus)) = Bool.true := by
      simp [modulus]; omega
    simp only [this, ite_true, Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw]
    simp only [reduceCtorEq, false_iff]
    exact fun ⟨_, x, y, _⟩ => h ⟨x, y⟩

private theorem hash_ok (pre v : List Nat) :
    (mint_semantics_helper% evaluatePersistentHash) ctx pre = .ok v ↔
      ctx.persistentHash32 pre = .ok v ∧ ValidDigest v := by
  mint_unfold_semantics evaluatePersistentHash
  unfold ValidDigest
  cases e : ctx.persistentHash32 pre with
  | error _ => simp [Bind.bind, Except.bind]
  | ok out =>
    by_cases h : out.length = 32 ∧ ∀ b ∈ out, b < 256
    · have : (out.length != 32 || !out.all (· ≤ 255)) = Bool.false := by
        simp [h.1]; exact fun b m => Nat.le_of_lt_succ (h.2 b m)
      simp only [this, Bind.bind, Except.bind, Bool.false_eq_true, ite_false, pure, Except.pure]
      simp only [Except.ok.injEq]
      exact ⟨fun e => e ▸ ⟨rfl, h⟩, And.left⟩
    · have : (out.length != 32 || !out.all (· ≤ 255)) = Bool.true := by
        simp only [Bool.or_eq_true, bne_iff_ne, Bool.not_eq_true', List.all_eq_false,
          decide_eq_true_eq]
        by_cases len : out.length = 32
        · right
          simp only [len, true_and, Classical.not_forall] at h
          obtain ⟨b, m, big⟩ := h
          exact ⟨b, m, by omega⟩
        · exact Or.inl len
      simp only [this, Bind.bind, Except.bind, ite_true, throw, throwThe, MonadExceptOf.throw]
      simp only [reduceCtorEq, false_iff, Except.ok.injEq]
      exact fun ⟨e, v⟩ => h (e ▸ v)

private theorem hash_vector (ctx : EvalContext) (env : EvalEnv) {values : List (Expr (.bytes 32))}
    (some_ : 1 ≤ values.length) (few : values.length ≤ 32) :
    (Expr.persistentHashVector32 values).eval ctx env =
      (values.mapM (fun e : Expr (.bytes 32) => e.eval ctx env) >>= fun xs =>
        (mint_semantics_helper% evaluatePersistentHash) ctx xs.flatten) := by
  have loop (values : List (Expr (.bytes 32))) (before : List Nat) :
      (forIn values before fun value (acc : List Nat) => do
        pure (.yield (acc ++ (← Expr.eval ctx env value)))) =
      (values.mapM (fun e : Expr (.bytes 32) => e.eval ctx env)).map
        fun xs => before ++ xs.flatten := by
    induction values generalizing before with
    | nil => simp [pure, Except.pure, Except.map]
    | cons value values ih =>
      rw [List.forIn_cons, List.mapM_cons]
      cases value.eval ctx env with
      | error _ => rfl
      | ok x =>
        refine (ih (before ++ x)).trans ?_
        cases values.mapM (fun e : Expr (.bytes 32) => e.eval ctx env) with
        | error _ => rfl
        | ok xs => simp [Except.map, bind, Except.bind, pure, Except.pure]
  rw [Expr.eval]
  have a : (decide (values.length < 1) || decide (values.length > 32)) = Bool.false :=
    Bool.or_eq_false_iff.mpr ⟨decide_eq_false (by omega), decide_eq_false (by omega)⟩
  simp only [a, Bool.false_eq_true, ite_false]
  rw [loop]
  cases values.mapM (fun e : Expr (.bytes 32) => e.eval ctx env) <;> rfl

private theorem hash_native_two (ctx : EvalContext) (env : EvalEnv) (a b : Expr .native) :
    (Expr.persistentHashNativeVector [a, b]).eval ctx env =
      (a.eval ctx env >>= fun x => b.eval ctx env >>= fun y =>
        (mint_semantics_helper% evaluatePersistentHash) ctx
          ((mint_semantics_helper% nativeFieldBytesLE) x ++
            (mint_semantics_helper% nativeFieldBytesLE) y)) := by
  rw [Expr.eval]
  cases ha : a.eval ctx env <;> cases hb : b.eval ctx env <;>
    simp [Bind.bind, Except.bind, pure, Except.pure, ha, hb]

/-- A curve row holds its oracle's result as soon as either side of the call accepts. -/
private theorem curve_row (modulus : ctx.modulus = Field.modulus) {r : Except String (Nat × Nat)}
    {d : String} (defines : w.point d = orOrigin r)
    (good : (r = .ok (w.point d) ∧ ValidPoint ctx (w.point d)) ∨
      ∃ v, (r >>= (mint_semantics_helper% checkedJubjubPoint) ctx) = .ok v) :
    (r >>= (mint_semantics_helper% checkedJubjubPoint) ctx) = .ok (w.point d) ∧
      r = .ok (w.point d) ∧ ValidPoint ctx (w.point d) := by
  rcases good with ⟨eq, valid⟩ | ⟨v, eq⟩
  · refine ⟨?_, eq, valid⟩
    rw [eq]
    exact (point_ok modulus _ _).mpr ⟨rfl, valid⟩
  · obtain ⟨p, ok, check⟩ := bind_ok eq
    obtain ⟨rfl, valid⟩ := (point_ok modulus _ _).mp check
    subst ok
    have : w.point d = p := defines
    rw [this]
    exact ⟨eq, rfl, valid⟩

/-- The limb wires of a valid 32-byte value, and the row that splits it. -/
private theorem limb_row (defined : ∀ step ∈ steps, Defines ctx w step) {d lo hi : String}
    (split : wires steps (fun lo hi => row (.bytesIntoNatives d lo hi)) = some (lo, hi))
    {v : List Nat} (at_ : w.digest d = v) (valid : ValidDigest v) :
    Rep.Is ctx w (.bytes (.reference hi) (.reference lo)) (.bytes 32) v ∧
      Holds ctx hash w (row (.bytesIntoNatives d lo hi)) := by
  have limbs := defined _ (wires_mem split)
  have lower : w.native lo = scalar (low v) := by
    have := limbs (lo, _) (List.mem_cons_self ..)
    rwa [Has, at_] at this
  have upper : w.native hi = scalar (high v) := by
    have := limbs (hi, _) (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    rwa [Has, at_] at this
  refine ⟨⟨valid, upper, lower⟩, ?_⟩
  obtain ⟨small, top, eq⟩ := ConfidentialTokenMintSeedCompleteness.unpack valid
  change ValidDigest (w.digest d) ∧ (w.native lo).val < 2 ^ 248 ∧ (w.native hi).val < 256 ∧
    w.digest d = littleEndian (w.native lo).val 31 ++ [(w.native hi).val]
  rw [at_, lower, upper]
  exact ⟨valid, small, top, eq⟩

private theorem digest_row {alignment : List Atom} {inputs : List Operand} {pre : List Nat}
    {rows : List Step} {f : Found} (defined : ∀ step ∈ steps, Defines ctx w step)
    (found : digestOf steps alignment inputs rows = some f)
    (packed : preimage alignment (inputs.map (·.read w.native)) = some pre)
    (good : Good ctx hash w steps ((mint_semantics_helper% evaluatePersistentHash) ctx pre))
    (before : ∀ step ∈ rows, Holds ctx hash w step) :
    ∃ v, (mint_semantics_helper% evaluatePersistentHash) ctx pre = .ok v ∧
      f.rep.Is ctx w (.bytes 32) v ∧ f.bits = [] ∧ ∀ step ∈ f.rows, Holds ctx hash w step := by
  obtain ⟨d, hashed, found⟩ := bind_some found
  obtain ⟨⟨lo, hi⟩, split, found⟩ := bind_some found
  cases found
  have here := defined _ (wire_mem hashed) (d, _) (List.mem_cons_self ..)
  have result : ∃ v, ctx.persistentHash32 pre = .ok v ∧ ValidDigest v := by
    rcases good with all | ⟨_, v, eq⟩
    · obtain ⟨bytes, eq, digest, valid⟩ := all _ (wire_mem hashed)
      rw [packed] at eq
      cases eq
      exact ⟨_, digest, valid⟩
    · exact ⟨v, (hash_ok _ _).mp eq⟩
  obtain ⟨v, digest, valid⟩ := result
  have at_ : w.digest d = v := by
    simpa [Has, packed, digest, Except.toOption] using here
  obtain ⟨is, holds⟩ := limb_row (hash := hash) defined split at_ valid
  exact ⟨v, (hash_ok _ _).mpr ⟨digest, valid⟩, is, rfl, List.forall_mem_cons.mpr
    ⟨⟨pre, packed, at_.symm ▸ ⟨digest, valid⟩⟩, List.forall_mem_cons.mpr ⟨holds, before⟩⟩⟩

private theorem in_field {n : Nat} (modulus : ctx.modulus = Field.modulus) (x : Scalar)
    (eq : x.val = n) : n < ctx.modulus := by
  rw [modulus, ← eq]; exact x.isLt

theorem Rep.Is.unique {rep : Rep} {v u : ty.Denote} (a : rep.Is ctx w ty v)
    (b : rep.Is ctx w ty u) : v = u := by
  cases rep <;> cases ty <;> simp only [Rep.Is] at a b <;> try contradiction
  case field.bool =>
    rw [a] at b
    cases v <;> cases u <;> first | rfl | exact absurd b (by decide)
  case bytes.bytes n =>
    by_cases h : n = 32
    · subst h
      simp only at a b
      rw [(ConfidentialTokenMintSeedCompleteness.unpack a.1).2.2,
        (ConfidentialTokenMintSeedCompleteness.unpack b.1).2.2]
      have hi := a.2.1.symm.trans b.2.1
      have lo := a.2.2.symm.trans b.2.2
      unfold high at hi
      unfold low at lo
      rw [hi, lo]
    · simp [h] at a
  all_goals first | exact a.symm.trans b | exact a.1.symm.trans b.1

theorem Rep.Is.canonical (modulus : ctx.modulus = Field.modulus) {rep : Rep} {v : ty.Denote}
    (a : rep.Is ctx w ty v) : (mint_semantics_helper% canonical) ctx ty v = Bool.true := by
  rw [canonical_eq]
  cases rep <;> cases ty <;> simp only [Rep.Is] at a <;> try contradiction
  case field.native => simpa using in_field modulus _ a
  case field.bool => rfl
  case field.uint => simp [a.2.1, a.2.2, in_field modulus _ a.1]
  case bytes.bytes n =>
    by_cases h : n = 32
    · subst h
      simp only at a
      simp only [a.1.1, beq_self_eq_true, Bool.true_and, List.all_eq_true, decide_eq_true_eq]
      exact fun b m => Nat.le_of_lt_succ (a.1.2 b m)
    · simp [h] at a
  case exponent.jubjubScalar => rw [← a]; exact decide_eq_true (Fin.isLt _)
  case point.jubjubPoint => simp [modulus, a.2.1, a.2.2.1, a.2.2.2, Except.isOk, Except.toBool]

theorem Rep.Is.as_pack {rep : Rep} {v : ty.Denote} (a : rep.Is ctx w ty v) :
    (Value.pack ty v).as ty = some v := by
  cases rep <;> cases ty <;> simp only [Rep.Is] at a <;> try contradiction
  case bytes.bytes n =>
    by_cases h : n = 32
    · subst h
      simp only at a
      have : v.all (· ≤ 255) = Bool.true := by
        simp only [List.all_eq_true, decide_eq_true_eq]
        exact fun b m => Nat.le_of_lt_succ (a.1.2 b m)
      simp [Value.pack, Value.as, a.1.1, this]
    · simp [h] at a
  all_goals simp [Value.pack, Value.as]

theorem ref_eval (modulus : ctx.modulus = Field.modulus) {name : String} {rep : Rep}
    {v : ty.Denote} (at_ : env.lookup name = some (Value.pack ty v)) (is : rep.Is ctx w ty v) :
    (Expr.ref name : Expr ty).eval ctx env = .ok v := by
  simp [Expr.eval, at_, is.as_pack, is.canonical modulus, pure, Except.pure]

theorem Bound.cons (bound : Bound ctx w Γ env) {name : String} {rep : Rep} {v : ty.Denote}
    (is : rep.Is ctx w ty v) :
    Bound ctx w ((name, (ty, rep)) :: Γ) ((name, Value.pack ty v) :: env) := by
  intro n t r look
  rw [List.lookup_cons] at look ⊢
  cases h : n == name <;> rw [h] at look
  · exact bound _ _ _ look
  · cases look; exact ⟨v, rfl, is⟩

/-- Field subtraction agrees with natural subtraction exactly when the difference
stays in the minuend's range. -/
private theorem field_sub {p x y m n : Nat} (hx : x ≤ m) (hy : y ≤ n)
    (room : m + 1 + n ≤ p) :
    (y ≤ x → (x + (p - y) % p) % p = x - y) ∧ (x < y → m + 1 ≤ (x + (p - y) % p) % p) := by
  constructor
  · intro le
    by_cases h : y = 0
    · subst h
      simp only [Nat.sub_zero, Nat.mod_self, Nat.add_zero]
      exact Nat.mod_eq_of_lt (by omega)
    · rw [Nat.mod_eq_of_lt (show p - y < p by omega), show x + (p - y) = x - y + p by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  · intro lt
    rw [Nat.mod_eq_of_lt (show p - y < p by omega), Nat.mod_eq_of_lt (by omega)]
    omega

private theorem same_field {a b : Scalar} : (a.val == b.val) = decide (a = b) := by
  by_cases h : a = b
  · simp [h]
  · rw [decide_eq_false h]; exact beq_false_of_ne fun e => h (Fin.ext e)

/-- The claim of `locate_sound` for one expression. -/
private def SoundAt (ctx : EvalContext) (hash : Hash) (w : Witness) (steps : List Step)
    (fuel : Nat) {ty : Ty} (e : Expr ty) : Prop :=
  ∀ {Γ : Symbols} {env : EvalEnv} {f : Found}, locate steps fuel Γ e = some f →
    Bound ctx w Γ env → Good ctx hash w steps (e.eval ctx env) →
    ∃ v, e.eval ctx env = .ok v ∧ f.rep.Is ctx w ty v ∧ f.Ok ctx hash w

private abbrev Sound (ctx : EvalContext) (hash : Hash) (w : Witness) (steps : List Step)
    (fuel : Nat) : Prop :=
  ∀ {ty : Ty} {e : Expr ty}, SoundAt ctx hash w steps fuel e

variable {fuel : Nat}

private theorem comparisons_mem {a : Operand} {limit width : Nat} {step : Step}
    (mem : step ∈ comparisons steps a limit width) : step ∈ steps ∧
      ∃ d, step = instr (.assert (.reference d)) ∧
        instr (.lessThan a (.immediate (scalar limit)) width d) ∈ steps := by
  obtain ⟨s, inside, found⟩ := List.mem_filterMap.mp mem
  obtain ⟨d, _, found⟩ := List.exists_of_findSome?_eq_some found
  dsimp only at found
  split at found <;> cases found
  rename_i both
  exact ⟨both.2, d, rfl, both.1 ▸ inside⟩

/-- The rows of a maximum hold exactly when the operand stays within it. -/
private theorem limit_rows (defined : ∀ step ∈ steps, Defines ctx w step) {maximum : Nat}
    {a : Operand} {rows : List Step} (found : limitRows steps maximum a = some rows)
    (small : maximum ≤ ScalarPolicy.maxUint) :
    (∀ step ∈ rows, step ∈ steps) ∧
      ((∀ step ∈ rows, Holds ctx hash w step) ↔ (a.read w.native).val ≤ maximum) := by
  obtain ⟨_, range, found⟩ := bind_some found
  have range : instr (.bits a (Nat.log2 maximum + 1)) ∈ steps := by simpa [guard] using range
  split at found
  · rename_i power
    cases found
    refine ⟨by simpa using range, ?_⟩
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    change (a.read w.native).val < _ ↔ _
    rw [← power]
    exact Nat.lt_succ_iff
  · obtain ⟨_, room, found⟩ := bind_some found
    obtain ⟨_, some_, found⟩ := bind_some found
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

/-- Rows found for a maximum that already holds are accepted, and missing rows add nothing. -/
private theorem limit_known (defined : ∀ step ∈ steps, Defines ctx w step) {maximum : Nat}
    {a : Operand} (small : maximum ≤ ScalarPolicy.maxUint)
    (within : (a.read w.native).val ≤ maximum) :
    ∀ step ∈ (limitRows steps maximum a).getD [], Holds ctx hash w step := by
  cases found : limitRows steps maximum a with
  | none => simp
  | some rows => exact (limit_rows defined found small).2.mpr within

private theorem sum_value (defined : ∀ step ∈ steps, Defines ctx w step) {a b c : Operand}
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

private theorem chosen_value (defined : ∀ step ∈ steps, Defines ctx w step) {g a b c : Operand}
    (found : chosen steps g a b = some c) :
    c.read w.native = if g.read w.native = one then a.read w.native else b.read w.native := by
  unfold chosen at found
  split at found
  · rename_i d at_
    cases found
    exact defined _ (wire_mem at_) _ (List.mem_cons_self ..)
  · split at found <;> cases found
    rename_i eq
    subst eq
    exact (ite_self _).symm

private theorem Found.Ok.prepend {f : Found} {rows : List Step} {rep : Rep}
    (a : f.Ok ctx hash w) (b : ∀ step ∈ rows, Holds ctx hash w step) :
    Found.Ok ctx hash w ⟨rep, rows ++ f.rows, f.bits⟩ :=
  ⟨List.forall_mem_append.mpr ⟨b, a.rows⟩, a.bits⟩

private theorem sound_native (modulus : ctx.modulus = Field.modulus) {n : Nat} :
    SoundAt ctx hash w steps (fuel + 1) (.native n) := by
  intro Γ env f found bound good
  simp only [locate] at found
  obtain ⟨_, small, eq⟩ := bind_some found
  cases eq
  have small : n < Field.modulus := by simpa [guard] using small
  exact ⟨n, by simp [Expr.eval, modulus, small, pure, Except.pure],
    scalar_no_wrap _ small, by simp, by simp⟩

private theorem sound_bool {b : _root_.Bool} :
    SoundAt ctx hash w steps (fuel + 1) (.bool b) := by
  intro Γ env f found bound good
  simp only [locate] at found
  cases found; exact ⟨b, by simp [Expr.eval], rfl, by simp, by simp⟩

private theorem sound_uint (modulus : ctx.modulus = Field.modulus) {maximum n : Nat} :
    SoundAt ctx hash w steps (fuel + 1) (.uint maximum n) := by
  intro Γ env f found bound good
  simp only [locate] at found
  obtain ⟨_, small, eq⟩ := bind_some found
  cases eq
  have small : maximum ≤ ScalarPolicy.maxUint ∧ n ≤ maximum := by simpa [guard] using small
  have fits := Nat.lt_of_le_of_lt (Nat.le_trans small.2 small.1) ScalarPolicy.maxUint_lt_native
  exact ⟨n, by simp [Expr.eval, canonical_eq, modulus, small, fits, pure, Except.pure],
    ⟨scalar_no_wrap _ fits, small⟩, by simp, by simp⟩

private theorem sound_bytes32Literal {values : List Nat} :
    SoundAt ctx hash w steps (fuel + 1) (.bytes32Literal values) := by
  intro Γ env f found bound good
  simp only [locate] at found
  obtain ⟨_, ok, eq⟩ := bind_some found
  cases eq
  have ok : (values.length == 32 && values.all (· ≤ 255)) = Bool.true := by
    simpa [guard] using ok
  refine ⟨values, by simp only [Expr.eval, ok, ite_true]; rfl, ⟨?_, rfl, rfl⟩, by simp, by simp⟩
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at ok
  exact ⟨ok.1, fun b m => Nat.lt_succ_of_le (ok.2 b m)⟩

private theorem sound_ref (modulus : ctx.modulus = Field.modulus) {name : String} :
    SoundAt ctx hash w steps (fuel + 1) (.ref name : Expr ty) := by
  intro Γ env f found bound good
  simp only [locate] at found
  obtain ⟨⟨t, rep⟩, look, found⟩ := bind_some found
  obtain ⟨_, same, eq⟩ := bind_some found
  cases eq
  have same : t = ty := by simpa [guard] using same
  subst same
  obtain ⟨v, at_, is⟩ := bound _ _ _ look
  exact ⟨v, ref_eval modulus at_ is, is, by simp, by simp⟩

private theorem sound_disclose (ih : Sound ctx hash w steps fuel)
    {span : SourceSpan} {value : Expr ty} :
    SoundAt ctx hash w steps (fuel + 1) (.disclose span value) := by
  intro Γ env f found bound good
  simp only [locate] at found
  rw [Expr.eval] at good ⊢
  exact ih found bound good

private theorem sound_letE (ih : Sound ctx hash w steps fuel)
    {source : Ty} {name : String} {value : Expr source} {body : Expr ty} :
    SoundAt ctx hash w steps (fuel + 1) (.letE name value body) := by
  intro Γ env f found bound good
  simp only [locate] at found
  obtain ⟨v, one, found⟩ := bind_some found
  obtain ⟨b, two, eq⟩ := bind_some found
  cases eq
  rw [Expr.eval] at good ⊢
  obtain ⟨x, ok, is, fine⟩ := ih one bound good.bind
  obtain ⟨y, ok', is', fine'⟩ := ih two (bound.cons is) (good.after ok)
  exact ⟨y, then_ok ok ok', is', fine.append fine'⟩

private theorem sound_jubjubScalarFromNative (defined : ∀ step ∈ steps, Defines ctx w step)
    (ih : Sound ctx hash w steps fuel) {value : Expr .native} :
    SoundAt ctx hash w steps (fuel + 1) (.jubjubScalarFromNative value) := by
  intro Γ env f found bound good
  simp only [locate] at found
  obtain ⟨v, one, found⟩ := bind_some found
  split at found <;> try contradiction
  rename_i a rep
  obtain ⟨d, at_, eq⟩ := bind_some found
  cases eq
  rw [Expr.eval] at good ⊢
  obtain ⟨x, ok, is, fine⟩ := ih one bound good.bind
  rw [rep] at is
  have := defined _ (wire_mem at_) _ (List.mem_cons_self ..)
  refine ⟨_, then_ok ok rfl, ?_, fine.rows, fine.bits⟩
  change (w.exponent d).val = _
  rw [show w.exponent d = _ from this, ← is]

private theorem sound_jubjubScalarToNative (modulus : ctx.modulus = Field.modulus)
    (defined : ∀ step ∈ steps, Defines ctx w step) (ih : Sound ctx hash w steps fuel)
    {value : Expr .jubjubScalar} :
    SoundAt ctx hash w steps (fuel + 1) (.jubjubScalarToNative value) := by
  intro Γ env f found bound good
  simp only [locate] at found
  obtain ⟨v, one, found⟩ := bind_some found
  split at found <;> try contradiction
  rename_i k rep
  obtain ⟨d, at_, eq⟩ := bind_some found
  cases eq
  rw [Expr.eval] at good ⊢
  obtain ⟨x, ok, is, fine⟩ := ih one bound good.bind
  rw [rep] at is
  have := defined _ (wire_mem at_) _ (List.mem_cons_self ..)
  have fits : x < Field.modulus := by
    rw [← show (w.exponent k).val = x from is]
    exact Nat.lt_trans (Fin.isLt _) scalarOrder_lt
  refine ⟨x, then_ok ok (by simp [modulus, fits, pure, Except.pure]), ?_, fine.rows, fine.bits⟩
  change (w.native d).val = _
  rw [show w.native d = _ from this, show (w.exponent k).val = x from is]
  exact scalar_no_wrap _ fits

private theorem sound_jubjubMulGenerator (modulus : ctx.modulus = Field.modulus)
    (defined : ∀ step ∈ steps, Defines ctx w step) (ih : Sound ctx hash w steps fuel)
    {value : Expr .jubjubScalar} :
    SoundAt ctx hash w steps (fuel + 1) (.jubjubMulGenerator value) := by
  intro Γ env f found bound good
  simp only [locate] at found
  obtain ⟨v, one, found⟩ := bind_some found
  split at found <;> try contradiction
  rename_i k rep
  obtain ⟨d, at_, eq⟩ := bind_some found
  cases eq
  rw [Expr.eval] at good ⊢
  obtain ⟨x, ok, is, fine⟩ := ih one bound good.bind
  rw [rep] at is
  cases is
  obtain ⟨run, held⟩ := curve_row modulus (defined _ (wire_mem at_) _ (List.mem_cons_self ..))
    ((good.after ok).imp (fun all => all _ (wire_mem at_)) And.right)
  exact ⟨_, then_ok ok run, ⟨rfl, held.2⟩, fine.cons held⟩

private theorem sound_jubjubMul (modulus : ctx.modulus = Field.modulus)
    (defined : ∀ step ∈ steps, Defines ctx w step) (ih : Sound ctx hash w steps fuel)
    {point : Expr .jubjubPoint} {value : Expr .jubjubScalar} :
    SoundAt ctx hash w steps (fuel + 1) (.jubjubMul point value) := by
  intro Γ env f found bound good
  simp only [locate] at found
  obtain ⟨v, one, found⟩ := bind_some found
  obtain ⟨u, two, found⟩ := bind_some found
  split at found <;> try contradiction
  rename_i a rep
  split at found <;> try contradiction
  rename_i k rep'
  obtain ⟨d, at_, eq⟩ := bind_some found
  cases eq
  rw [Expr.eval] at good ⊢
  obtain ⟨x, ok, is, fine⟩ := ih one bound good.bind
  obtain ⟨y, ok', is', fine'⟩ := ih two bound (good.after ok).bind
  rw [rep] at is
  rw [rep'] at is'
  cases is'
  obtain ⟨rfl, valid⟩ := is
  obtain ⟨run, held⟩ := curve_row modulus (defined _ (wire_mem at_) _ (List.mem_cons_self ..))
    (((good.after ok).after ok').imp (fun all => (all _ (wire_mem at_)).2) And.right)
  exact ⟨_, then_ok ok (then_ok ok' run), ⟨rfl, held.2⟩,
    (fine.append (rep := .point d) fine').cons ⟨valid, held⟩⟩

private theorem sound_jubjubAdd (modulus : ctx.modulus = Field.modulus)
    (defined : ∀ step ∈ steps, Defines ctx w step) (ih : Sound ctx hash w steps fuel)
    {left right : Expr .jubjubPoint} :
    SoundAt ctx hash w steps (fuel + 1) (.jubjubAdd left right) := by
  intro Γ env f found bound good
  simp only [locate] at found
  obtain ⟨v, one, found⟩ := bind_some found
  obtain ⟨u, two, found⟩ := bind_some found
  split at found <;> try contradiction
  rename_i a rep
  split at found <;> try contradiction
  rename_i b rep'
  obtain ⟨d, at_, eq⟩ := bind_some found
  cases eq
  rw [Expr.eval] at good ⊢
  obtain ⟨x, ok, is, fine⟩ := ih one bound good.bind
  obtain ⟨y, ok', is', fine'⟩ := ih two bound (good.after ok).bind
  rw [rep] at is
  rw [rep'] at is'
  obtain ⟨rfl, valid⟩ := is
  obtain ⟨rfl, valid'⟩ := is'
  obtain ⟨run, held⟩ := curve_row modulus (defined _ (wire_mem at_) _ (List.mem_cons_self ..))
    (((good.after ok).after ok').imp (fun all => (all _ (wire_mem at_)).2.2) And.right)
  exact ⟨_, then_ok ok (then_ok ok' run), ⟨rfl, held.2⟩,
    (fine.append (rep := .point d) fine').cons ⟨valid, valid', held⟩⟩

private theorem sound_jubjubNeg (modulus : ctx.modulus = Field.modulus)
    (defined : ∀ step ∈ steps, Defines ctx w step) (ih : Sound ctx hash w steps fuel)
    {point : Expr .jubjubPoint} :
    SoundAt ctx hash w steps (fuel + 1) (.jubjubNeg point) := by
  intro Γ env f found bound good
  simp only [locate] at found
  obtain ⟨v, one, found⟩ := bind_some found
  split at found <;> try contradiction
  rename_i a rep
  obtain ⟨d, at_, eq⟩ := bind_some found
  cases eq
  rw [Expr.eval] at good ⊢
  obtain ⟨x, ok, is, fine⟩ := ih one bound good.bind
  rw [rep] at is
  obtain ⟨rfl, valid⟩ := is
  obtain ⟨run, held⟩ := curve_row modulus (defined _ (wire_mem at_) _ (List.mem_cons_self ..))
    ((good.after ok).imp (fun all => (all _ (wire_mem at_)).2) And.right)
  exact ⟨_, then_ok ok run, ⟨rfl, held.2⟩, fine.cons ⟨valid, held⟩⟩

/-- The comparison rows accept as soon as the decoded point is valid. -/
theorem pointRows_hold {a b : Operand} {d x y : String}
    (defined : ∀ step ∈ steps, Defines ctx w step)
    (one : row (.fromCoordinates a b d) ∈ steps) (two : row (.intoCoordinates d x y) ∈ steps)
    (decoded : ctx.jubjub.fromCoordinates (a.read w.native).val (b.read w.native).val =
      .ok (w.point d)) (valid : ValidPoint ctx (w.point d)) :
    ∀ step ∈ pointRows a b d x y, Holds ctx hash w step := by
  have here : w.point d = ((a.read w.native).val, (b.read w.native).val) :=
    defined _ one _ (List.mem_cons_self ..)
  have limbs := defined _ two
  have left : w.native x = a.read w.native := by
    have := limbs (x, _) (List.mem_cons_self ..)
    rwa [Has, here, scalar_val] at this
  have right : w.native y = b.read w.native := by
    have := limbs (y, _) (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    rwa [Has, here, scalar_val] at this
  simp only [pointRows, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
    and_true]
  refine ⟨⟨here, decoded, valid⟩, ⟨valid, ?_⟩, left.symm, right.symm⟩
  rw [left, right, here]

private theorem sound_jubjubFromCoordinates (modulus : ctx.modulus = Field.modulus)
    (defined : ∀ step ∈ steps, Defines ctx w step) (ih : Sound ctx hash w steps fuel)
    {left right : Expr .native} :
    SoundAt ctx hash w steps (fuel + 1) (.jubjubFromCoordinates left right) := by
  intro Γ env f found bound good
  simp only [locate] at found
  obtain ⟨v, one, found⟩ := bind_some found
  obtain ⟨u, two, found⟩ := bind_some found
  split at found <;> try contradiction
  rename_i a rep
  split at found <;> try contradiction
  rename_i b rep'
  obtain ⟨d, at_, found⟩ := bind_some found
  obtain ⟨⟨s, t⟩, split, eq⟩ := bind_some found
  cases eq
  rw [Expr.eval] at good ⊢
  obtain ⟨x, ok, is, fine⟩ := ih one bound good.bind
  obtain ⟨y, ok', is', fine'⟩ := ih two bound (good.after ok).bind
  rw [rep] at is
  rw [rep'] at is'
  cases is
  cases is'
  have here : w.point d = _ := defined _ (wire_mem at_) _ (List.mem_cons_self ..)
  have last := (good.after ok).after ok'
  have held : ctx.jubjub.fromCoordinates (a.read w.native).val (b.read w.native).val =
      .ok (w.point d) ∧ ValidPoint ctx (w.point d) := by
    rcases last with all | ⟨law, p, eq⟩
    · exact (all _ (wire_mem at_)).2
    · obtain ⟨q, run, check⟩ := bind_ok eq
      obtain ⟨rfl, valid⟩ := (point_ok modulus _ _).mp check
      rw [here, ← law run]
      exact ⟨run, valid⟩
  have before := fine.append (rep := .point d) fine'
  refine ⟨_, then_ok ok (then_ok ok' (then_ok held.1 ((point_ok modulus _ _).mpr
    ⟨rfl, held.2⟩))), ⟨rfl, held.2⟩, fun step mem => ?_, before.bits⟩
  exact (List.mem_append.mp mem).elim
    (pointRows_hold defined (wire_mem at_) (wires_mem split) held.1 held.2 step) (before.rows _)

private theorem sound_jubjubCoordinate (defined : ∀ step ∈ steps, Defines ctx w step)
    (ih : Sound ctx hash w steps fuel) {point : Expr .jubjubPoint} {index : Nat} :
    SoundAt ctx hash w steps (fuel + 1) (.jubjubCoordinate point index) := by
  intro Γ env f found bound good
  simp only [locate] at found
  obtain ⟨v, one, found⟩ := bind_some found
  split at found <;> try contradiction
  rename_i a rep
  obtain ⟨⟨x, y⟩, at_, found⟩ := bind_some found
  rw [Expr.eval] at good ⊢
  obtain ⟨p, ok, is, fine⟩ := ih one bound good.bind
  rw [rep] at is
  obtain ⟨rfl, valid⟩ := is
  have first : w.native x = _ := defined _ (wires_mem at_) (x, _) (List.mem_cons_self ..)
  have second : w.native y = _ := defined _ (wires_mem at_) (y, _)
    (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  have xv : (w.native x).val = (w.point a).1 := by
    rw [first]; exact scalar_no_wrap _ valid.1
  have yv : (w.native y).val = (w.point a).2 := by
    rw [second]; exact scalar_no_wrap _ valid.2.1
  have held : Holds ctx hash w (row (.intoCoordinates a x y)) := ⟨valid, by rw [xv, yv]⟩
  dsimp only at found
  split at found <;> try contradiction
  · cases found; exact ⟨_, then_ok ok rfl, xv, fine.cons held⟩
  · cases found; exact ⟨_, then_ok ok rfl, yv, fine.cons held⟩

private theorem sound_persistentHash32 (defined : ∀ step ∈ steps, Defines ctx w step)
    (ih : Sound ctx hash w steps fuel) {value : Expr (.bytes 32)} :
    SoundAt ctx hash w steps (fuel + 1) (.persistentHash32 value) := by
  intro Γ env f found bound good
  simp only [locate] at found
  obtain ⟨v, one, found⟩ := bind_some found
  split at found <;> try contradiction
  rename_i hi lo rep
  obtain ⟨r, two, eq⟩ := bind_some found
  cases eq
  rw [Expr.eval] at good ⊢
  obtain ⟨x, ok, is, fine⟩ := ih one bound good.bind
  rw [rep] at is
  have packed : preimage [.bytes32] ([hi, lo].map (·.read w.native)) = some x := by
    simp only [List.map_cons, List.map_nil, is.2.1, is.2.2]
    exact ConfidentialTokenMintSeedCompleteness.digest_preimage is.1
  obtain ⟨y, run, is', _, rows⟩ := digest_row defined two packed (good.after ok) fine.rows
  exact ⟨y, then_ok ok run, is', rows, fine.bits⟩

private theorem sound_persistentHashNative (defined : ∀ step ∈ steps, Defines ctx w step)
    (ih : Sound ctx hash w steps fuel) {value : Expr .native} :
    SoundAt ctx hash w steps (fuel + 1) (.persistentHashNative value) := by
  intro Γ env f found bound good
  simp only [locate] at found
  obtain ⟨v, one, found⟩ := bind_some found
  split at found <;> try contradiction
  rename_i a rep
  obtain ⟨r, two, eq⟩ := bind_some found
  cases eq
  rw [Expr.eval] at good ⊢
  obtain ⟨x, ok, is, fine⟩ := ih one bound good.bind
  rw [rep] at is
  have packed : preimage [.field] ([a].map (·.read w.native)) =
      some ((mint_semantics_helper% nativeFieldBytesLE) x) := by
    rw [ConfidentialTokenMintBalanceConstruction.source_field_bytes, ← is]
    simp [preimage]
  obtain ⟨y, run, is', _, rows⟩ := digest_row defined two packed (good.after ok) fine.rows
  exact ⟨y, then_ok ok run, is', rows, fine.bits⟩

private theorem valid_bytes (n : Nat) : ValidDigest (littleEndian n 32) := by
  have bytes (n k : Nat) : ∀ b ∈ littleEndian n k, b < 256 := by
    induction k generalizing n with
    | zero => simp [littleEndian]
    | succ k ih => exact List.forall_mem_cons.mpr ⟨Nat.mod_lt _ (by decide), ih _⟩
  exact ⟨by simp [littleEndian], bytes n 32⟩

private theorem sound_toBytes32 (defined : ∀ step ∈ steps, Defines ctx w step)
    (ih : Sound ctx hash w steps fuel) {source : Ty} {value : Expr source} :
    SoundAt ctx hash w steps (fuel + 1) (.toBytes32 value) := by
  intro Γ env f found bound good
  simp only [locate] at found
  cases source <;> dsimp only at found <;> try contradiction
  obtain ⟨v, one, found⟩ := bind_some found
  split at found <;> try contradiction
  rename_i a rep
  obtain ⟨d, two, found⟩ := bind_some found
  obtain ⟨⟨lo, hi⟩, split, eq⟩ := bind_some found
  cases eq
  rw [Expr.eval] at good ⊢
  obtain ⟨x, ok, is, fine⟩ := ih one bound good.bind
  rw [rep] at is
  have at_ : w.digest d = littleEndian x 32 := by
    have := defined _ (wire_mem two) (d, _) (List.mem_singleton_self _)
    rw [Has] at this
    rw [this, ← is]
    rfl
  obtain ⟨is', holds⟩ := limb_row (hash := hash) defined split at_ (valid_bytes x)
  exact ⟨littleEndian x 32,
    then_ok ok (by rw [ConfidentialTokenMintBalanceConstruction.source_field_bytes]; rfl), is',
    fine.cons holds⟩

private theorem sound_bytesField (modulus : ctx.modulus = Field.modulus)
    (ih : Sound ctx hash w steps fuel) {length : Nat} {value : Expr (.bytes length)} {index : Nat} :
    SoundAt ctx hash w steps (fuel + 1) (.bytesField value index) := by
  intro Γ env f found bound good
  simp only [locate] at found
  by_cases long : length = 32
  case neg =>
    split at found <;> rename_i same eq <;> first | contradiction | cases eq | skip
    exact absurd rfl long
  subst long
  obtain ⟨v, one, found⟩ := bind_some found
  split at found <;> try contradiction
  rename_i hi lo rep
  rw [Expr.eval] at good ⊢
  obtain ⟨x, ok, is, fine⟩ := ih one bound good.bind
  rw [rep] at is
  obtain ⟨top, rest⟩ := ConfidentialTokenMintInputCompleteness.chunks is.1
  obtain ⟨small, upper, _⟩ := ConfidentialTokenMintInputCompleteness.packed is.1
  have lt : low x < Field.modulus := Nat.lt_trans small (by decide)
  have ht : high x < Field.modulus := Nat.lt_trans upper (by decide)
  split at found <;> try contradiction
  · cases found
    refine ⟨high x, then_ok ok ?_, ?_, fine.rows, fine.bits⟩
    · rw [top]; simp [modulus, high] at ht ⊢; exact ite_eq_left ht
    · change (hi.read w.native).val = _; rw [is.2.1]; exact scalar_no_wrap _ ht
  · cases found
    refine ⟨low x, then_ok ok ?_, ?_, fine.rows, fine.bits⟩
    · rw [rest]; simp [modulus, low] at lt ⊢; exact ite_eq_left lt
    · change (lo.read w.native).val = _; rw [is.2.2]; exact scalar_no_wrap _ lt

private theorem sound_add (modulus : ctx.modulus = Field.modulus)
    (defined : ∀ step ∈ steps, Defines ctx w step) (ih : Sound ctx hash w steps fuel)
    {left right : Expr .native} :
    SoundAt ctx hash w steps (fuel + 1) (.add left right) := by
  intro Γ env f found bound good
  simp only [locate] at found
  obtain ⟨v, one, found⟩ := bind_some found
  obtain ⟨u, two, found⟩ := bind_some found
  split at found <;> try contradiction
  rename_i a rep
  split at found <;> try contradiction
  rename_i b rep'
  obtain ⟨c, at_, eq⟩ := bind_some found
  cases eq
  have pos : (ctx.modulus == 0) = Bool.false := by rw [modulus]; rfl
  simp only [Expr.eval, pos, Bool.false_eq_true, ite_false] at good ⊢
  obtain ⟨x, ok, is, fine⟩ := ih one bound good.bind
  obtain ⟨y, ok', is', fine'⟩ := ih two bound (good.after ok).bind
  rw [rep] at is
  rw [rep'] at is'
  refine ⟨_, then_ok ok (then_ok ok' rfl), ?_, fine.append fine'⟩
  change (c.read w.native).val = _
  rw [sum_value defined at_, ← is, ← is', modulus]
  rfl

private theorem sound_uadd (modulus : ctx.modulus = Field.modulus)
    (defined : ∀ step ∈ steps, Defines ctx w step) (ih : Sound ctx hash w steps fuel)
    {m n : Nat} {left : Expr (.uint m)} {right : Expr (.uint n)} :
    SoundAt ctx hash w steps (fuel + 1) (.uadd left right) := by
  intro Γ env f found bound good
  simp only [locate] at found
  obtain ⟨_, small, found⟩ := bind_some found
  have small : m + n ≤ ScalarPolicy.maxUint := by simpa [guard] using small
  obtain ⟨v, one, found⟩ := bind_some found
  obtain ⟨u, two, found⟩ := bind_some found
  split at found <;> try contradiction
  rename_i a rep
  split at found <;> try contradiction
  rename_i b rep'
  obtain ⟨c, at_, eq⟩ := bind_some found
  cases eq
  rw [Expr.eval] at good ⊢
  obtain ⟨x, ok, is, fine⟩ := ih one bound good.bind
  obtain ⟨y, ok', is', fine'⟩ := ih two bound (good.after ok).bind
  rw [rep] at is
  rw [rep'] at is'
  have within : x + y ≤ m + n := Nat.add_le_add is.2.2 is'.2.2
  have value : (c.read w.native).val = x + y := by
    rw [sum_value defined at_, is.1, is'.1]
    exact scalar_no_wrap _ (Nat.lt_of_le_of_lt (Nat.le_trans within small)
      ScalarPolicy.maxUint_lt_native)
  have total : Rep.Is ctx w (.field c) (.uint (m + n)) (x + y) := ⟨value, small, within⟩
  have fits := total.canonical modulus
  rw [canonical_eq] at fits
  refine ⟨x + y, then_ok ok (then_ok ok' ?_), total,
    (fine.append (rep := v.rep) fine').prepend (limit_known defined small (value ▸ within))⟩
  mint_unfold_semantics scalarCast
  exact ite_eq_left fits

private theorem sound_assertE (ih : Sound ctx hash w steps fuel) {condition : Expr .bool}
    {body : Expr ty} : SoundAt ctx hash w steps (fuel + 1) (.assertE condition body) := by
  intro Γ env f found bound good
  simp only [locate] at found
  obtain ⟨c, one, found⟩ := bind_some found
  split at found <;> try contradiction
  rename_i g rep
  obtain ⟨_, emitted, found⟩ := bind_some found
  obtain ⟨b, two, eq⟩ := bind_some found
  cases eq
  have emitted : g = .immediate NativeRelation.one ∨ instr (.assert g) ∈ steps := by
    simpa [guard, Decidable.or_iff_not_imp_left] using emitted
  have shape : (Expr.assertE condition body).eval ctx env = (condition.eval ctx env >>= fun t =>
      if t then body.eval ctx env else .error "helper assertion failed") := by
    rw [Expr.eval]
    cases condition.eval ctx env with
    | error _ => rfl
    | ok t => cases t <;> rfl
  rw [shape] at good ⊢
  obtain ⟨t, ok, is, fine⟩ := ih one bound good.bind
  rw [rep] at is
  have flag : g.read w.native = bit t := is
  have rest := good.after ok
  have holds : t = Bool.true := by
    rcases t with _ | _
    · rcases rest with all | ⟨_, _, eq⟩
      · rcases emitted with rfl | mem
        · exact absurd flag (by change NativeRelation.one ≠ zero; decide)
        · exact absurd flag (all _ mem)
      · cases eq
    · rfl
  subst holds
  obtain ⟨x, ok', is', fine'⟩ := ih two bound rest
  have both := fine.append (rep := b.rep) fine'
  have asserted : g.read w.native ≠ zero := by rw [flag]; decide
  exact ⟨x, then_ok ok ok', is', List.forall_mem_cons.mpr ⟨asserted, both.rows⟩,
    List.forall_mem_cons.mpr ⟨.inr flag, both.bits⟩⟩

private theorem sound_select (defined : ∀ step ∈ steps, Defines ctx w step)
    (ih : Sound ctx hash w steps fuel) {condition : Expr .bool} {yes no : Expr ty} :
    SoundAt ctx hash w steps (fuel + 1) (.select condition yes no) := by
  intro Γ env f found bound good
  simp only [locate] at found
  obtain ⟨c, zeroth, found⟩ := bind_some found
  obtain ⟨v, one, found⟩ := bind_some found
  obtain ⟨u, two, found⟩ := bind_some found
  split at found <;> try contradiction
  rename_i g rep''
  split at found <;> try contradiction
  rename_i a rep
  split at found <;> try contradiction
  rename_i b rep'
  obtain ⟨d, at_, eq⟩ := bind_some found
  cases eq
  rw [Expr.eval] at good ⊢
  obtain ⟨t, ok'', is'', fine''⟩ := ih zeroth bound good.bind
  obtain ⟨x, ok, is, fine⟩ := ih one bound (good.after ok'').bind
  obtain ⟨y, ok', is', fine'⟩ := ih two bound ((good.after ok'').after ok).bind
  rw [rep''] at is''
  rw [rep] at is
  rw [rep'] at is'
  have here := chosen_value defined at_
  have flag : g.read w.native = bit t := is''
  refine ⟨_, then_ok ok'' (then_ok ok (then_ok ok' rfl)), ?_, ?_⟩
  · rw [flag] at here
    have here : d.read w.native = if t then a.read w.native else b.read w.native := by
      rw [here]; cases t <;> rfl
    cases t <;> cases ty <;> simp only [Rep.Is, here] at is is' ⊢ <;>
      first | contradiction | exact is | exact is'
  · refine ⟨((fine''.append (rep := v.rep) fine).append (rep := v.rep) fine').rows,
      List.forall_mem_cons.mpr
        ⟨?_, ((fine''.append (rep := v.rep) fine).append (rep := v.rep) fine').bits⟩⟩
    rw [flag]; cases t
    · exact Or.inl rfl
    · exact Or.inr rfl

/-- The encoded product of two selected Bool constants is the conjunction. -/
private theorem conjunction_value (defined : ∀ step ∈ steps, Defines ctx w step)
    {a b : Operand} {d : String} {x y : _root_.Bool}
    (found : conjunction steps a b = some d) (left : a.read w.native = bit x)
    (right : b.read w.native = bit y) : w.native d = bit (x && y) := by
  obtain ⟨yes, atYes, found⟩ := bind_some found
  obtain ⟨no, atNo, found⟩ := bind_some found
  obtain ⟨p, atLeft, found⟩ := bind_some found
  obtain ⟨q, atRight, found⟩ := bind_some found
  obtain ⟨r, atBoth, found⟩ := bind_some found
  have yes_ : w.native yes = one := defined _ (wire_mem atYes) _ (List.mem_cons_self ..)
  have no_ : w.native no = zero := defined _ (wire_mem atNo) _ (List.mem_cons_self ..)
  have p_ : w.native p = if a.read w.native = one then w.native yes else w.native no :=
    defined _ (wire_mem atLeft) _ (List.mem_cons_self ..)
  have q_ : w.native q = if b.read w.native = one then w.native yes else w.native no :=
    defined _ (wire_mem atRight) _ (List.mem_cons_self ..)
  have r_ : w.native r = scalar (w.native p * w.native q) :=
    defined _ (wire_mem atBoth) _ (List.mem_cons_self ..)
  have d_ : w.native d = scalar (w.native r + zero) :=
    defined _ (wire_mem found) _ (List.mem_cons_self ..)
  rw [d_, r_, p_, q_, left, right, yes_, no_]
  cases x <;> cases y <;> decide

private theorem sound_ult (defined : ∀ step ∈ steps, Defines ctx w step)
    (ih : Sound ctx hash w steps fuel) {m n : Nat}
    {left : Expr (.uint m)} {right : Expr (.uint n)} :
    SoundAt ctx hash w steps (fuel + 1) (.ult left right) := by
  intro Γ env f found bound good
  simp only [locate] at found
  obtain ⟨v, one, found⟩ := bind_some found
  obtain ⟨u, two, found⟩ := bind_some found
  split at found <;> try contradiction
  rename_i a rep
  split at found <;> try contradiction
  rename_i b rep'
  obtain ⟨_, _, found⟩ := bind_some found
  obtain ⟨d, at_, eq⟩ := bind_some found
  cases eq
  rw [Expr.eval] at good ⊢
  obtain ⟨x, ok, is, fine⟩ := ih one bound good.bind
  obtain ⟨y, ok', is', fine'⟩ := ih two bound (good.after ok).bind
  rw [rep] at is
  rw [rep'] at is'
  have top : max m n < 2 ^ (Nat.log2 (max m n) + 1) := Nat.lt_log2_self
  have fixed := defined _ (wire_mem at_) _ (List.mem_cons_self ..)
  simp only [Has, is.1, is'.1] at fixed
  have value := fixed (Nat.lt_of_le_of_lt (Nat.le_trans is.2.2 (Nat.le_max_left m n)) top)
    (Nat.lt_of_le_of_lt (Nat.le_trans is'.2.2 (Nat.le_max_right m n)) top)
  refine ⟨decide (x < y), then_ok ok (then_ok ok' rfl), value,
    (fine.append (rep := v.rep) fine').rows, List.forall_mem_cons.mpr
      ⟨?_, (fine.append (rep := v.rep) fine').bits⟩⟩
  change w.native d = _ ∨ w.native d = _
  rw [value]
  cases decide (x < y) <;> simp [bit]

private theorem inverted_value (defined : ∀ step ∈ steps, Defines ctx w step)
    {a flag : Operand} {d : String} {x : _root_.Bool}
    (found : inverted steps a = some (d, flag)) (left : a.read w.native = bit x) :
    w.native d = bit (!x) ∧ (flag.read w.native = zero ∨ flag.read w.native = one) := by
  obtain ⟨_, at_, eq⟩ := bind_some found
  cases eq
  have fixed : w.native _ = if a.read w.native = one then zero else one :=
    defined _ (wire_mem at_) _ (List.mem_cons_self ..)
  rw [fixed, left]
  cases x <;> decide

private theorem typedGate_value (defined : ∀ step ∈ steps, Defines ctx w step)
    {a b flag : Operand} {d : String} {x y exclusive : _root_.Bool}
    (found : typedGate steps exclusive a b = some (d, flag)) (left : a.read w.native = bit x)
    (right : b.read w.native = bit y) :
    w.native d = bit (if exclusive then x != y else x || y) ∧
      (flag.read w.native = zero ∨ flag.read w.native = one) := by
  obtain ⟨yes, atYes, found⟩ := bind_some found
  obtain ⟨no, atNo, found⟩ := bind_some found
  obtain ⟨p, atLeft, found⟩ := bind_some found
  obtain ⟨q, atRight, found⟩ := bind_some found
  obtain ⟨⟨r, g⟩, gate, found⟩ := bind_some found
  obtain ⟨_, out, eq⟩ := bind_some found
  cases eq
  have yes_ : w.native yes = one := defined _ (wire_mem atYes) _ (List.mem_cons_self ..)
  have no_ : w.native no = zero := defined _ (wire_mem atNo) _ (List.mem_cons_self ..)
  have p_ : w.native p = if a.read w.native = one then w.native yes else w.native no :=
    defined _ (wire_mem atLeft) _ (List.mem_cons_self ..)
  have q_ : w.native q = if b.read w.native = one then w.native yes else w.native no :=
    defined _ (wire_mem atRight) _ (List.mem_cons_self ..)
  have encoded : w.native _ = scalar (w.native r + zero) :=
    defined _ (wire_mem out) _ (List.mem_cons_self ..)
  rw [encoded]
  cases exclusive
  · obtain ⟨_, at_, eq⟩ := bind_some gate
    cases eq
    have result : w.native _ = if w.native p = one then one else w.native q :=
      defined _ (wire_mem at_) _ (List.mem_cons_self ..)
    rw [left, yes_, no_] at p_
    rw [right, yes_, no_] at q_
    simp only [Operand.read, result, p_, q_]
    cases x <;> cases y <;> decide
  · obtain ⟨e, at_, inv⟩ := bind_some gate
    have test : (Operand.reference e).read w.native = bit (decide (w.native p = w.native q)) :=
      defined _ (wire_mem at_) _ (List.mem_cons_self ..)
    obtain ⟨result, flagOk⟩ := inverted_value defined inv test
    refine ⟨?_, flagOk⟩
    rw [result, p_, q_, left, right, yes_, no_]
    cases x <;> cases y <;> decide

private theorem exclusiveGate_value (defined : ∀ step ∈ steps, Defines ctx w step)
    {a b flag : Operand} {d : String} {x y : _root_.Bool}
    {l r : Expr .bool} (found : exclusiveGate steps l r a b = some (d, flag))
    (left : a.read w.native = bit x)
    (right : b.read w.native = bit y) :
    w.native d = bit (x != y) ∧ (flag.read w.native = zero ∨ flag.read w.native = one) := by
  unfold exclusiveGate at found
  split at found
  · rename_i literal
    obtain ⟨_, rfl⟩ := literal
    cases x
    · exact absurd left (by change one ≠ zero; decide)
    · simpa using inverted_value defined found right
  split at found
  · rename_i literal
    obtain ⟨_, rfl⟩ := literal
    cases y
    · exact absurd right (by change one ≠ zero; decide)
    · simpa using inverted_value defined found left
  exact typedGate_value defined found left right

private theorem sound_boolXor (defined : ∀ step ∈ steps, Defines ctx w step)
    (ih : Sound ctx hash w steps fuel) {left right : Expr .bool} :
    SoundAt ctx hash w steps (fuel + 1) (.boolXor left right) := by
  intro Γ env f found bound good
  simp only [locate] at found
  obtain ⟨v, one, found⟩ := bind_some found
  obtain ⟨u, two, found⟩ := bind_some found
  split at found <;> try contradiction
  rename_i a rep
  split at found <;> try contradiction
  rename_i b rep'
  obtain ⟨⟨d, g⟩, at_, eq⟩ := bind_some found
  cases eq
  rw [Expr.eval] at good ⊢
  obtain ⟨x, ok, is, fine⟩ := ih one bound good.bind
  obtain ⟨y, ok', is', fine'⟩ := ih two bound (good.after ok).bind
  rw [rep] at is
  rw [rep'] at is'
  have flag : ∀ {c : Operand} {z : _root_.Bool}, c.read w.native = bit z →
      c.read w.native = zero ∨ c.read w.native = NativeRelation.one := by
    intro c z eq
    rw [eq]
    cases z
    · exact Or.inl rfl
    · exact Or.inr rfl
  obtain ⟨value, flagOk⟩ := exclusiveGate_value defined at_ is is'
  have joined : (Operand.reference d).read w.native = bit (x != y) := value
  exact ⟨x != y, then_ok ok (then_ok ok' rfl), joined,
    (fine.append (rep := v.rep) fine').rows, List.forall_mem_cons.mpr ⟨flag joined,
      List.forall_mem_cons.mpr ⟨flagOk, List.forall_mem_cons.mpr ⟨flag is,
        List.forall_mem_cons.mpr ⟨flag is', (fine.append (rep := v.rep) fine').bits⟩⟩⟩⟩⟩

private theorem sound_boolOr (defined : ∀ step ∈ steps, Defines ctx w step)
    (ih : Sound ctx hash w steps fuel) {left right : Expr .bool} :
    SoundAt ctx hash w steps (fuel + 1) (.boolOr left right) := by
  intro Γ env f found bound good
  simp only [locate] at found
  obtain ⟨v, one, found⟩ := bind_some found
  obtain ⟨u, two, found⟩ := bind_some found
  split at found <;> try contradiction
  rename_i a rep
  split at found <;> try contradiction
  rename_i b rep'
  obtain ⟨⟨d, g⟩, at_, eq⟩ := bind_some found
  cases eq
  rw [Expr.eval] at good ⊢
  obtain ⟨x, ok, is, fine⟩ := ih one bound good.bind
  obtain ⟨y, ok', is', fine'⟩ := ih two bound (good.after ok).bind
  rw [rep] at is
  rw [rep'] at is'
  have flag : ∀ {c : Operand} {z : _root_.Bool}, c.read w.native = bit z →
      c.read w.native = zero ∨ c.read w.native = NativeRelation.one := by
    intro c z eq
    rw [eq]
    cases z
    · exact Or.inl rfl
    · exact Or.inr rfl
  obtain ⟨value, flagOk⟩ := typedGate_value defined at_ is is'
  have joined : (Operand.reference d).read w.native = bit (x || y) := value
  exact ⟨x || y, then_ok ok (then_ok ok' rfl), joined,
    (fine.append (rep := v.rep) fine').rows, List.forall_mem_cons.mpr ⟨flag joined,
      List.forall_mem_cons.mpr ⟨flagOk, List.forall_mem_cons.mpr ⟨flag is,
        List.forall_mem_cons.mpr ⟨flag is', (fine.append (rep := v.rep) fine').bits⟩⟩⟩⟩⟩

private theorem sound_boolAnd (defined : ∀ step ∈ steps, Defines ctx w step)
    (ih : Sound ctx hash w steps fuel) {left right : Expr .bool} :
    SoundAt ctx hash w steps (fuel + 1) (.boolAnd left right) := by
  intro Γ env f found bound good
  simp only [locate] at found
  obtain ⟨v, one, found⟩ := bind_some found
  obtain ⟨u, two, found⟩ := bind_some found
  split at found <;> try contradiction
  rename_i a rep
  split at found <;> try contradiction
  rename_i b rep'
  obtain ⟨d, at_, eq⟩ := bind_some found
  cases eq
  rw [Expr.eval] at good ⊢
  obtain ⟨x, ok, is, fine⟩ := ih one bound good.bind
  obtain ⟨y, ok', is', fine'⟩ := ih two bound (good.after ok).bind
  rw [rep] at is
  rw [rep'] at is'
  have flag : ∀ {c : Operand} {z : _root_.Bool}, c.read w.native = bit z →
      c.read w.native = zero ∨ c.read w.native = NativeRelation.one := by
    intro c z eq
    rw [eq]
    cases z
    · exact Or.inl rfl
    · exact Or.inr rfl
  have joined : (Operand.reference d).read w.native = bit (x && y) :=
    conjunction_value defined at_ is is'
  exact ⟨x && y, then_ok ok (then_ok ok' rfl), joined,
    (fine.append (rep := v.rep) fine').rows, List.forall_mem_cons.mpr ⟨flag joined,
      List.forall_mem_cons.mpr ⟨flag is, List.forall_mem_cons.mpr ⟨flag is',
        (fine.append (rep := v.rep) fine').bits⟩⟩⟩⟩

private theorem sound_eq (defined : ∀ step ∈ steps, Defines ctx w step)
    (ih : Sound ctx hash w steps fuel) {t : Ty} {left right : Expr t} :
    SoundAt ctx hash w steps (fuel + 1) (.eq left right) := by
  intro Γ env f found bound good
  simp only [locate] at found
  obtain ⟨v, one, found⟩ := bind_some found
  obtain ⟨u, two, found⟩ := bind_some found
  rw [Expr.eval] at good ⊢
  obtain ⟨x, ok, is, fine⟩ := ih one bound good.bind
  obtain ⟨y, ok', is', fine'⟩ := ih two bound (good.after ok).bind
  split at found <;> try contradiction
  · rename_i a b rep rep'
    obtain ⟨d, at_, eq⟩ := bind_some found
    cases eq
    rw [rep] at is
    rw [rep'] at is'
    have here : w.native d = _ := defined _ (wire_mem at_) _ (List.mem_cons_self ..)
    refine ⟨_, then_ok ok (then_ok ok' rfl), ?_, ?_⟩
    · change w.native d = _
      rw [here]
      congr 1
      cases t <;> simp only [Rep.Is] at is is'
      case native => subst is; subst is'; exact same_field.symm
      case bool => rw [is, is']; cases x <;> cases y <;> rfl
      case uint => rw [← is.1, ← is'.1]; exact same_field.symm
    · refine ⟨(fine.append (rep := v.rep) fine').rows, List.forall_mem_cons.mpr
        ⟨?_, (fine.append (rep := v.rep) fine').bits⟩⟩
      change w.native d = _ ∨ w.native d = _
      rw [here]
      cases decide (a.read w.native = b.read w.native) <;> simp [bit]
  · rename_i a b rep rep'
    obtain ⟨d, at_, eq⟩ := bind_some found
    cases eq
    rw [rep] at is
    rw [rep'] at is'
    have here : w.native d = _ := defined _ (wire_mem at_) _ (List.mem_cons_self ..)
    cases t <;> simp only [Rep.Is] at is is'
    obtain ⟨rfl, valid⟩ := is
    obtain ⟨rfl, valid'⟩ := is'
    refine ⟨_, then_ok ok (then_ok ok' rfl), ?_, ?_⟩
    · change w.native d = _
      rw [here]
      congr 1
    · refine ⟨((fine.append (rep := v.rep) fine').cons (rep := v.rep)
          (step := .base (.pointTest a b d)) ⟨valid, valid', here⟩).rows,
        List.forall_mem_cons.mpr ⟨?_, (fine.append (rep := v.rep) fine').bits⟩⟩
      change w.native d = _ ∨ w.native d = _
      rw [here]
      cases decide (w.point a = w.point b) <;> simp [bit]

private theorem joined_sound (ih : Sound ctx hash w steps fuel) {values : List (Expr (.bytes 32))}
    {parts : List Found} (found : values.mapM (locate steps fuel Γ) = some parts)
    {inputs bits : List Operand} {rows : List Step}
    (join : joined parts = some (inputs, rows, bits))
    (bound : Bound ctx w Γ env) (good : Good ctx hash w steps (values.mapM (·.eval ctx env))) :
    ∃ xs, values.mapM (·.eval ctx env) = .ok xs ∧
      preimage (List.replicate values.length .bytes32) (inputs.map (·.read w.native)) =
        some xs.flatten ∧ (∀ step ∈ rows, Holds ctx hash w step) ∧
      ∀ a ∈ bits, a.read w.native = zero ∨ a.read w.native = one := by
  induction values generalizing parts inputs bits rows with
  | nil => cases found; cases join; exact ⟨[], rfl, rfl, by simp, by simp⟩
  | cons value values rest =>
    rw [List.mapM_cons] at found good
    obtain ⟨f, one, found⟩ := bind_some found
    obtain ⟨fs, two, found⟩ := bind_some found
    cases found
    simp only [joined] at join
    split at join <;> try contradiction
    rename_i hi lo rep
    obtain ⟨⟨inputs, rows, bits⟩, tail, join⟩ := bind_some join
    cases join
    obtain ⟨x, ok, is, fine⟩ := ih one bound good.bind
    obtain ⟨xs, oks, packed, holds, flags⟩ := rest two tail (good.after ok).bind
    rw [rep] at is
    obtain ⟨small, top, eq⟩ := ConfidentialTokenMintSeedCompleteness.unpack is.1
    refine ⟨x :: xs, ?_, ?_, List.forall_mem_append.mpr ⟨fine.rows, holds⟩,
      List.forall_mem_append.mpr ⟨fine.bits, flags⟩⟩
    · rw [List.mapM_cons]
      exact then_ok ok (then_ok oks rfl)
    · simp only [List.length_cons, List.replicate_succ, List.map_cons, is.2.1, is.2.2, high, low,
        preimage, ite_eq_left (And.intro top small), packed, Option.map_some, List.flatten_cons,
        ← eq]

private theorem sound_persistentHashVector32 (defined : ∀ step ∈ steps, Defines ctx w step)
    (ih : Sound ctx hash w steps fuel) {values : List (Expr (.bytes 32))} :
    SoundAt ctx hash w steps (fuel + 1) (.persistentHashVector32 values) := by
  intro Γ env f found bound good
  simp only [locate] at found
  obtain ⟨_, size, found⟩ := bind_some found
  obtain ⟨parts, each, found⟩ := bind_some found
  obtain ⟨⟨inputs, rows, bits⟩, join, found⟩ := bind_some found
  obtain ⟨r, digest, eq⟩ := bind_some found
  cases eq
  have size : 1 ≤ values.length ∧ values.length ≤ 32 := by simpa [guard] using size
  rw [hash_vector ctx env size.1 size.2] at good ⊢
  obtain ⟨xs, ok, packed, holds, flags⟩ := joined_sound ih each join bound good.bind
  obtain ⟨y, run, is, _, rows⟩ := digest_row defined digest packed (good.after ok) holds
  exact ⟨y, then_ok ok run, is, rows, flags⟩

private theorem sound_persistentHashNativeVector (defined : ∀ step ∈ steps, Defines ctx w step)
    (ih : Sound ctx hash w steps fuel) {values : List (Expr .native)} :
    SoundAt ctx hash w steps (fuel + 1) (.persistentHashNativeVector values) := by
  intro Γ env f found bound good
  simp only [locate] at found
  rcases values with _ | ⟨first, _ | ⟨second, _ | _⟩⟩ <;> dsimp only at found <;>
    try contradiction
  obtain ⟨v, one, found⟩ := bind_some found
  obtain ⟨u, two, found⟩ := bind_some found
  split at found <;> try contradiction
  rename_i a rep
  split at found <;> try contradiction
  rename_i b rep'
  obtain ⟨r, three, eq⟩ := bind_some found
  cases eq
  rw [hash_native_two] at good ⊢
  obtain ⟨x, ok, is, fine⟩ := ih one bound good.bind
  obtain ⟨y, ok', is', fine'⟩ := ih two bound (good.after ok).bind
  rw [rep] at is
  rw [rep'] at is'
  have both := fine.append (rep := v.rep) fine'
  have packed : preimage [.field, .field] ([a, b].map (·.read w.native)) =
      some ((mint_semantics_helper% nativeFieldBytesLE) x ++
        (mint_semantics_helper% nativeFieldBytesLE) y) := by
    simp only [ConfidentialTokenMintBalanceConstruction.source_field_bytes]
    rw [← is, ← is']
    simp [preimage]
  obtain ⟨z, run, isz, _, rows⟩ :=
    digest_row defined three packed ((good.after ok).after ok') both.rows
  exact ⟨z, then_ok ok (then_ok ok' run), isz, rows, both.bits⟩

/-- A narrowing conversion keeps the value within its maximum, from either side. -/
private theorem limited (defined : ∀ step ∈ steps, Defines ctx w step) {k x : Nat} {a : Operand}
    {rows : List Step} (range : limitRows steps k a = some rows)
    (small : k ≤ ScalarPolicy.maxUint) (value : (a.read w.native).val = x)
    (good : Good ctx hash w steps
      (if k ≤ ScalarPolicy.maxUint && x ≤ k && x < ctx.modulus then Except.ok x
        else .error "scalar conversion exceeds unsigned bound")) : x ≤ k := by
  rcases good with all | ⟨_, _, done⟩
  · obtain ⟨inside, exact_⟩ := limit_rows (hash := hash) defined range small
    exact value ▸ exact_.mp fun step mem => all step (inside step mem)
  · split at done <;> try contradiction
    rename_i fits
    simp only [Bool.and_eq_true, decide_eq_true_eq] at fits
    exact fits.1.2

private theorem sound_cast (modulus : ctx.modulus = Field.modulus)
    (defined : ∀ step ∈ steps, Defines ctx w step)
    (ih : Sound ctx hash w steps fuel) {source : Ty} {value : Expr source} :
    SoundAt ctx hash w steps (fuel + 1) (.cast ty value) := by
  intro Γ env f found bound good
  simp only [locate] at found
  cases source <;> cases ty <;> dsimp only at found <;> try contradiction
  case native.native =>
    have shape : (Expr.cast .native value).eval ctx env = (value.eval ctx env >>= fun n =>
        if n < ctx.modulus then Except.ok n else .error "noncanonical scalar conversion") := by
      rw [Expr.eval]; rfl
    rw [shape] at good ⊢
    obtain ⟨x, ok, is, fine⟩ := ih found bound good.bind
    have fits : x < ctx.modulus := by simpa [canonical_eq] using is.canonical modulus
    exact ⟨x, then_ok ok (ite_eq_left fits), is, fine⟩
  case uint.native m =>
    have shape : (Expr.cast .native value).eval ctx env = (value.eval ctx env >>= fun n =>
        if n < ctx.modulus then Except.ok n else .error "noncanonical scalar conversion") := by
      rw [Expr.eval]; rfl
    rw [shape] at good ⊢
    obtain ⟨x, ok, is, fine⟩ := ih found bound good.bind
    have eq : f.rep.Is ctx w .native x := by
      revert is; cases f.rep <;> simp only [Rep.Is, imp_self]
      exact And.left
    have fits : x < ctx.modulus := by simpa [canonical_eq] using eq.canonical modulus
    exact ⟨x, then_ok ok (ite_eq_left fits), eq, fine⟩
  case uint.uint m k =>
    obtain ⟨_, small, found⟩ := bind_some found
    have small : k ≤ ScalarPolicy.maxUint := by simpa [guard] using small
    obtain ⟨v, located, found⟩ := bind_some found
    have shape : (Expr.cast (.uint k) value).eval ctx env = (value.eval ctx env >>= fun n =>
        if k ≤ ScalarPolicy.maxUint && n ≤ k && n < ctx.modulus then Except.ok n
        else .error "scalar conversion exceeds unsigned bound") := by
      rw [Expr.eval]; rfl
    rw [shape] at good ⊢
    obtain ⟨x, ok, is, fine⟩ := ih located bound good.bind
    split at found <;> try contradiction
    rename_i a field
    rw [field] at is
    have within : x ≤ k ∧ f = { v with rows := f.rows, bits := v.bits } ∧
        f.Ok ctx hash w := by
      split at found
      · rename_i wide
        cases found
        have within := Nat.le_trans is.2.2 wide
        exact ⟨within, rfl, fine.prepend (limit_known defined small (is.1 ▸ within))⟩
      · obtain ⟨rows, range, found⟩ := bind_some found
        cases found
        have within := limited defined range small is.1 (good.after ok)
        exact ⟨within, rfl,
          fine.prepend ((limit_rows defined range small).2.mpr (is.1 ▸ within))⟩
    obtain ⟨within, same, fine⟩ := within
    have eq : f.rep.Is ctx w (.uint k) x := by
      rw [same]; change v.rep.Is _ _ _ _; rw [field]; exact ⟨is.1, small, within⟩
    exact ⟨x, then_ok ok (ite_eq_left (by simpa [canonical_eq] using eq.canonical modulus)),
      eq, fine⟩
  case native.uint k =>
    obtain ⟨_, small, found⟩ := bind_some found
    have small : k ≤ ScalarPolicy.maxUint := by simpa [guard] using small
    obtain ⟨v, located, found⟩ := bind_some found
    split at found <;> try contradiction
    rename_i a field
    obtain ⟨rows, range, found⟩ := bind_some found
    cases found
    have shape : (Expr.cast (.uint k) value).eval ctx env = (value.eval ctx env >>= fun n =>
        if k ≤ ScalarPolicy.maxUint && n ≤ k && n < ctx.modulus then Except.ok n
        else .error "scalar conversion exceeds unsigned bound") := by
      rw [Expr.eval]; rfl
    rw [shape] at good ⊢
    obtain ⟨x, ok, is, fine⟩ := ih located bound good.bind
    rw [field] at is
    have within := limited defined range small is (good.after ok)
    have eq : Rep.Is ctx w (.field a) (.uint k) x := ⟨is, small, within⟩
    refine ⟨x, then_ok ok (ite_eq_left (by simpa [canonical_eq] using eq.canonical modulus)),
      by rw [field]; exact eq,
      fine.prepend ((limit_rows defined range small).2.mpr (is ▸ within))⟩

private theorem sound_usub (modulus : ctx.modulus = Field.modulus)
    (defined : ∀ step ∈ steps, Defines ctx w step) (ih : Sound ctx hash w steps fuel)
    {m n : Nat} {left : Expr (.uint m)} {right : Expr (.uint n)} :
    SoundAt ctx hash w steps (fuel + 1) (.usub left right) := by
  intro Γ env f found bound good
  simp only [locate] at found
  obtain ⟨v, one, found⟩ := bind_some found
  obtain ⟨u, two, found⟩ := bind_some found
  split at found <;> try contradiction
  rename_i a rep
  split at found <;> try contradiction
  rename_i b rep'
  obtain ⟨_, bounds, found⟩ := bind_some found
  obtain ⟨neg, at_, found⟩ := bind_some found
  obtain ⟨d, at_', found⟩ := bind_some found
  obtain ⟨_, range, eq⟩ := bind_some found
  cases eq
  rw [Expr.eval] at good ⊢
  obtain ⟨x, ok, is, fine⟩ := ih one bound good.bind
  obtain ⟨y, ok', is', fine'⟩ := ih two bound (good.after ok).bind
  rw [rep] at is
  rw [rep'] at is'
  have bounds : m + 1 = 2 ^ Nat.log2 (m + 1) ∧ m + 1 + n ≤ Field.modulus := by
    simpa [guard] using bounds
  have range : instr (.bits (.reference d) (Nat.log2 (m + 1))) ∈ steps := by
    simpa [guard] using range
  have one' : w.native neg = _ := defined _ (wire_mem at_) _ (List.mem_cons_self ..)
  have two' : w.native d = _ := defined _ (wire_mem at_') _ (List.mem_cons_self ..)
  have value : (w.native d).val = (x + (Field.modulus - y) % Field.modulus) % Field.modulus := by
    rw [two']
    simp only [Operand.read, one']
    rw [← is.1, ← is'.1]
    rfl
  obtain ⟨le, lt⟩ := field_sub (p := Field.modulus) is.2.2 is'.2.2 bounds.2
  have top : x ≤ m := is.2.2
  have last := (good.after ok).after ok'
  have ordered : y ≤ x := by
    rcases last with all | ⟨_, z, eq⟩
    · refine Nat.le_of_not_lt fun h => ?_
      have small : (w.native d).val < 2 ^ Nat.log2 (m + 1) := all _ range
      have big := lt h
      omega
    · refine Nat.le_of_not_lt fun h => ?_
      simp only [h, ite_true] at eq
      cases eq
  have eq := value.trans (le ordered)
  have diff : Rep.Is ctx w (.field (.reference d)) (.uint m) (x - y) :=
    ⟨eq, is.2.1, Nat.le_trans (Nat.sub_le x y) top⟩
  have fits := diff.canonical modulus
  rw [canonical_eq] at fits
  refine ⟨x - y, then_ok ok (then_ok ok' ?_), diff, (fine.append (rep := v.rep) fine').cons ?_⟩
  · simp only [Nat.not_lt.mpr ordered, ite_false]
    mint_unfold_semantics scalarCast
    exact ite_eq_left fits
  · change (w.native d).val < _
    rw [← bounds.1, eq]
    exact Nat.lt_succ_of_le (Nat.le_trans (Nat.sub_le x y) top)

theorem locate_sound (modulus : ctx.modulus = Field.modulus)
    (defined : ∀ step ∈ steps, Defines ctx w step) {fuel : Nat} {e : Expr ty} {f : Found}
    (found : locate steps fuel Γ e = some f) (bound : Bound ctx w Γ env)
    (good : Good ctx hash w steps (e.eval ctx env)) :
    ∃ v, e.eval ctx env = .ok v ∧ f.rep.Is ctx w ty v ∧ f.Ok ctx hash w := by
  have all : Sound ctx hash w steps fuel := by
    clear found bound good
    induction fuel with
    | zero => intro ty e Γ env f found; cases found
    | succ fuel ih =>
      intro ty e
      cases e
      case native => exact sound_native modulus
      case bool => exact sound_bool
      case uint => exact sound_uint modulus
      case bytes32Literal => exact sound_bytes32Literal
      case ref => exact sound_ref modulus
      case disclose => exact sound_disclose ih
      case letE => exact sound_letE ih
      case jubjubScalarFromNative => exact sound_jubjubScalarFromNative defined ih
      case jubjubScalarToNative => exact sound_jubjubScalarToNative modulus defined ih
      case jubjubMulGenerator => exact sound_jubjubMulGenerator modulus defined ih
      case jubjubMul => exact sound_jubjubMul modulus defined ih
      case jubjubAdd => exact sound_jubjubAdd modulus defined ih
      case jubjubNeg => exact sound_jubjubNeg modulus defined ih
      case jubjubFromCoordinates => exact sound_jubjubFromCoordinates modulus defined ih
      case jubjubCoordinate => exact sound_jubjubCoordinate defined ih
      case persistentHash32 => exact sound_persistentHash32 defined ih
      case persistentHashNative => exact sound_persistentHashNative defined ih
      case bytesField => exact sound_bytesField modulus ih
      case add => exact sound_add modulus defined ih
      case uadd => exact sound_uadd modulus defined ih
      case assertE => exact sound_assertE ih
      case ult => exact sound_ult defined ih
      case boolXor => exact sound_boolXor defined ih
      case boolOr => exact sound_boolOr defined ih
      case boolAnd => exact sound_boolAnd defined ih
      case select => exact sound_select defined ih
      case eq => exact sound_eq defined ih
      case persistentHashVector32 => exact sound_persistentHashVector32 defined ih
      case persistentHashNativeVector => exact sound_persistentHashNativeVector defined ih
      case toBytes32 => exact sound_toBytes32 defined ih
      case cast => exact sound_cast modulus defined ih
      case usub => exact sound_usub modulus defined ih
      all_goals
        intro Γ env f found
        simp only [locate] at found
        contradiction
  exact all found bound good

end OpenZeppelinPort.ConfidentialTokenNative
