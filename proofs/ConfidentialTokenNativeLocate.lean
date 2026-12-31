import proofs.ConfidentialTokenNativeSteps
import proofs.ConfidentialTokenMintBalanceConstruction

/-! Locate the wires that hold a source expression.

`locate` walks a source expression and looks up the row that computes each
subexpression. It returns the wires that hold the result and the rows that had
to accept for the evaluation to succeed. Wire names come from the decoded rows. -/
namespace OpenZeppelinPort.ConfidentialTokenNative

open Noctium Verification NativeRelation NativeRelationJson
open Zkir (Constraint HashAtom Witness ValidPoint ValidDigest)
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
  rows : List Constraint := []
  bits : List Operand := []

/-- The output wire of the first row of the given form. -/
def wire (steps : List Constraint) (form : String → Constraint) : Option String :=
  steps.findSome? fun s => (outNames s).find? fun n => s = form n

def wires (steps : List Constraint) (form : String → String → Constraint) : Option (String × String) :=
  steps.findSome? fun s => match outNames s with
    | [x, y] => if s = form x y then some (x, y) else none
    | _ => none

def digestOf (steps : List Constraint) (alignment : List HashAtom) (inputs : List Operand)
    (rows : List Constraint) : Option Found := do
  let d ← wire steps fun d => .persistentHash alignment inputs d
  let (lo, hi) ← wires steps fun lo hi => .bytesIntoNatives d lo hi
  return ⟨.bytes (.reference hi) (.reference lo),
    (.persistentHash alignment inputs d) :: (.bytesIntoNatives d lo hi) :: rows, []⟩

/-- The operands, rows and flags of a list of located addresses. -/
def joined : List Found → Option (List Operand × List Constraint × List Operand)
  | [] => some ([], [], [])
  | f :: rest => do
    let .bytes hi lo := f.rep | none
    let (inputs, rows, bits) ← joined rest
    return (hi :: lo :: inputs, f.rows ++ rows, f.bits ++ bits)

/-- The rows of a Boolean conjunction. Each operand selects a Bool constant, and the product
of the two selections is encoded as a field. -/
def conjunction (steps : List Constraint) (a b : Operand) : Option String := do
  let yes ← wire steps fun d => .add (.immediate one) (.immediate zero) d
  let no ← wire steps fun d => .add (.immediate zero) (.immediate zero) d
  let left ← wire steps fun d => .select a (.reference yes) (.reference no) d
  let right ← wire steps fun d => .select b (.reference yes) (.reference no) d
  let both ← wire steps fun d => .mul (.reference left) (.reference right) d
  wire steps fun d => .add (.reference both) (.immediate zero) d

def inverted (steps : List Constraint) (a : Operand) : Option (String × Operand) := do
  let d ← wire steps fun d => .select a (.immediate zero) (.immediate one) d
  return (d, a)

def typedGate (steps : List Constraint) (exclusive : _root_.Bool) (a b : Operand) :
    Option (String × Operand) := do
  let yes ← wire steps fun d => .add (.immediate one) (.immediate zero) d
  let no ← wire steps fun d => .add (.immediate zero) (.immediate zero) d
  let l ← wire steps fun d => .select a (.reference yes) (.reference no) d
  let r ← wire steps fun d => .select b (.reference yes) (.reference no) d
  let gate : Option (String × Operand) := if exclusive then do
      let eq ← wire steps fun d => .testEq (.reference l) (.reference r) d
      inverted steps (.reference eq)
    else do
      let d ← wire steps fun d => .select (.reference l) (.immediate one) (.reference r) d
      pure (d, Operand.reference l)
  let (result, flag) ← gate
  let dst ← wire steps fun d => .add (.reference result) (.immediate zero) d
  return (dst, flag)

private def literalTrue : Expr .bool → _root_.Bool
  | .bool Bool.true => Bool.true
  | _ => Bool.false

def exclusiveGate (steps : List Constraint) (left right : Expr .bool) (a b : Operand) :
    Option (String × Operand) :=
  if literalTrue left ∧ a = .immediate one then inverted steps b
  else if literalTrue right ∧ b = .immediate one then inverted steps a
  else typedGate steps Bool.true a b

/-- The asserted comparisons of an operand with a literal. A repeated check has its own output. -/
def comparisons (steps : List Constraint) (a : Operand) (limit width : Nat) : List Constraint :=
  steps.filterMap fun s => (outNames s).findSome? fun d =>
    let checked := Constraint.assert (.reference d)
    if s = (.lessThan a (.immediate (scalar limit)) width d) ∧ checked ∈ steps then
      some checked
    else none

/-- The rows that hold an operand to a maximum. A maximum that does not fill its bit width
needs a comparison with the next number as well. -/
def limitRows (steps : List Constraint) (maximum : Nat) (a : Operand) : Option (List Constraint) := do
  let width := Nat.log2 maximum + 1
  let range := Constraint.bits a width
  guard (range ∈ steps)
  if maximum + 1 = 2 ^ width then return [range]
  guard (maximum + 1 < 2 ^ width)
  let checks := comparisons steps a (maximum + 1) width
  guard (checks ≠ [])
  return range :: checks

def wideningRows (steps : List Constraint) (maximum : Nat) (a : Operand) : List Constraint :=
  let width := Nat.log2 maximum + 1
  (limitRows steps maximum a).getD
    (if maximum + 1 < 2 ^ width then comparisons steps a (maximum + 1) width else [])

/-- The operand that holds a sum. The compiler emits no row when a summand is literally zero. -/
def sumOf (steps : List Constraint) (a b : Operand) : Option Operand :=
  match wire steps fun d => (.add a b d) with
  | some d => some (.reference d)
  | none =>
    if a = .immediate zero then some b else if b = .immediate zero then some a else none

/-- The operand that holds a selection. Equal alternatives need no row. -/
def chosen (steps : List Constraint) (g a b : Operand) : Option Operand :=
  match wire steps fun d => (.select g a b d) with
  | some d => some (.reference d)
  | none => if a = b then some a else none

/-- Checks whether two wires select the same alternatives under the same condition. -/
def sameSelection (steps : List Constraint) (a b : Operand) : _root_.Bool :=
  a = b || match a, b with
    | .reference x, .reference y => steps.any fun
      | .select c yes no d => d = x && steps.contains (.select c yes no y)
      | _ => Bool.false
    | _, _ => Bool.false

/-- Finds the sum of the left operand and a negation of the selected right operand. -/
def differenceWire (steps : List Constraint) (a b : Operand) : Option String :=
  steps.findSome? fun
    | .add left (.reference n) d =>
      if left = a && steps.any (fun
          | .neg amount m => m = n && sameSelection steps b amount
          | _ => Bool.false) then some d else none
    | _ => none

private theorem sameSelection_read {ctx : EvalContext} {w : Witness} {steps : List Constraint}
    (defined : ∀ step ∈ steps, Defines ctx w step)
    {a b : Operand} (same : sameSelection steps a b = Bool.true) :
    a.read w.native = b.read w.native := by
  simp only [sameSelection, Bool.or_eq_true, decide_eq_true_eq] at same
  rcases same with rfl | same
  · rfl
  split at same <;> try contradiction
  rename_i x y
  obtain ⟨row, mem, eq⟩ := List.any_eq_true.mp same
  split at eq <;> try contradiction
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem] at eq
  obtain ⟨rfl, inside⟩ := eq
  have value {c yes no : Operand} {d : String} (h : Constraint.select c yes no d ∈ steps) :
      w.native d = if c.read w.native = one then yes.read w.native else no.read w.native :=
    defined _ h _ (List.mem_cons_self ..)
  exact (value mem).trans (value inside).symm

theorem differenceWire_read {ctx : EvalContext} {w : Witness} {steps : List Constraint}
    (defined : ∀ step ∈ steps, Defines ctx w step)
    {a b : Operand} {d : String} (found : differenceWire steps a b = some d) :
    w.native d = scalar ((a.read w.native).val + (scalar (Field.modulus - (b.read w.native).val)).val) := by
  obtain ⟨row, mem, eq⟩ := List.exists_of_findSome?_eq_some found
  split at eq <;> try contradiction
  split at eq <;> try contradiction
  rename_i left n out checked
  have result := Option.some.inj eq
  subst d
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at checked
  obtain ⟨leftEq, row, inside, same⟩ := checked
  subst left
  split at same <;> try contradiction
  rename_i amount m
  simp only [Bool.and_eq_true, decide_eq_true_eq] at same
  obtain ⟨nameEq, same⟩ := same
  subst m
  have neg : w.native n = scalar (Field.modulus - (amount.read w.native).val) :=
    defined _ inside _ (List.mem_cons_self ..)
  have sum : w.native out = _ := defined _ mem _ (List.mem_cons_self ..)
  rw [sum, sameSelection_read defined same]
  simp only [Operand.read, neg]

/-- Decode a point, then compare its coordinates with the operands. -/
def pointRows (a b : Operand) (d x y : String) : List Constraint :=
  [.fromCoordinates a b d, .intoCoordinates d x y, .equal a (.reference x),
    .equal b (.reference y)]

structure ByteRun where
  args : List Operand
  rows : List Constraint := []
  bits : List Operand := []

/-- Finds the multiplication for a run of low zero bytes. -/
def shiftBytes (steps : List Constraint) (count : Nat) (a : Operand) : Option Operand := do
  if count = 0 ∨ a = .immediate zero then return a
  return .reference (← wire steps fun d => .mul (.immediate (scalar (256 ^ count))) a d)

/-- Finds the little-endian packing rows, skipping literal zeros. -/
def packChunk (steps : List Constraint) (skip : Nat) : List Operand → Option Operand
  | [] => some (.immediate zero)
  | b :: rest => do
    if b = .immediate zero then packChunk steps (skip + 1) rest
    else
      let tail ← packChunk steps 0 rest
      let scaled ← shiftBytes steps 1 tail
      shiftBytes steps skip (← sumOf steps b scaled)

/-- Returns the high byte and the packed low 31 bytes in hash operand order. -/
def alignRun (steps : List Constraint) (n : Nat) (run : ByteRun) : Option Found := do
  guard (n = 32)
  let hi ← run.args[31]?
  let lo ← packChunk steps 0 (run.args.take 31)
  return ⟨.bytes hi lo, run.rows, run.bits⟩

/-- Returns one immediate per byte of a well-formed literal. -/
def literalRun (n : Nat) (values : List Nat) : Option ByteRun := do
  guard ((n ≤ maxByteLiteralLength && values.length == n && values.all (· ≤ 255)) = Bool.true)
  return {args := values.map fun b => .immediate (scalar b)}

abbrev FindUnsigned := {m : Nat} → Expr (.uint m) → Option Found

def widenedRun (find : FindUnsigned) : {ty : Ty} → Expr ty → Option ByteRun
  | .native, .cast (source := .uint m) .native value => do
    guard (m ≤ 255)
    let f ← find value
    let .field a := f.rep | none
    return ⟨a :: List.replicate 31 (.immediate zero), f.rows, f.bits⟩
  | _, _ => none

/-- Locates individual bytes before the circuit packs a 32-byte value. -/
def byteRun (find : FindUnsigned) : Nat → {n : Nat} → Expr (.bytes n) → Option ByteRun
  | 0, _, _ => none
  | _ + 1, _, .bytesLiteral n values => literalRun n values
  | _ + 1, _, .toBytes32 value => widenedRun find value
  | fuel + 1, _, .sliceBytes (length := length) value start stop => do
    guard (start ≤ stop ∧ stop ≤ length)
    let run ← byteRun find fuel value
    return {run with args := (run.args.drop start).take (stop - start)}
  | fuel + 1, _, .concatBytes left right => do
    let a ← byteRun find fuel left
    let b ← byteRun find fuel right
    return ⟨a.args ++ b.args, a.rows ++ b.rows, a.bits ++ b.bits⟩
  | _ + 1, _, _ => none

def locateRun (steps : List Constraint) (find : FindUnsigned) (fuel : Nat) {n : Nat}
    (e : Expr (.bytes n)) : Option Found := do
  alignRun steps n (← byteRun find fuel e)

def locateBytes (steps : List Constraint) (find : FindUnsigned) (fuel : Nat) :
    {ty : Ty} → Expr ty → Option Found
  | _, e@(.bytesLiteral ..) => locateRun steps find fuel e
  | _, e@(.sliceBytes ..) => locateRun steps find fuel e
  | _, e@(.concatBytes ..) => locateRun steps find fuel e
  | _, _ => none

def locate (steps : List Constraint) : Nat → Symbols → {ty : Ty} → Expr ty → Option Found
  | 0, _, _, _ => none
  | fuel + 1, Γ, ty, e => match ty, e with
    | _, .native n => do
      guard (n < Field.modulus)
      return ⟨.field (.immediate (scalar n)), [], []⟩
    | _, .bool b => return ⟨.field (.immediate (bit b)), [], [.immediate (bit b)]⟩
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
      let rows ← if n ≤ m then some (wideningRows steps m a) else limitRows steps m a
      return { v with rows := rows ++ v.rows }
    | _, .cast (source := .native) (.uint m) value => do
      guard (m ≤ ScalarPolicy.maxUint)
      let v ← locate steps fuel Γ value
      let .field a := v.rep | none
      return { v with rows := (← limitRows steps m a) ++ v.rows }
    | _, .assertE condition body => do
      let c ← locate steps fuel Γ condition
      let .field g := c.rep | none
      let row := Constraint.assert g
      guard (g = .immediate one ∨ row ∈ steps)
      let b ← locate steps fuel Γ body
      return ⟨b.rep, row :: (c.rows ++ b.rows), g :: (c.bits ++ b.bits)⟩
    | _, .jubjubScalarFromNative value => do
      let v ← locate steps fuel Γ value
      let .field a := v.rep | none
      return { v with rep := .exponent (← wire steps fun d => (.scalarFromNative a d)) }
    | _, .jubjubScalarToNative value => do
      let v ← locate steps fuel Γ value
      let .exponent k := v.rep | none
      return { v with rep := .field (.reference (← wire steps fun d => (.encode k d))) }
    | _, .jubjubMulGenerator scalar => do
      let v ← locate steps fuel Γ scalar
      let .exponent k := v.rep | none
      let d ← wire steps fun d => .mulGenerator k d
      return ⟨.point d, (.mulGenerator k d) :: v.rows, v.bits⟩
    | _, .jubjubMul point scalar => do
      let p ← locate steps fuel Γ point
      let s ← locate steps fuel Γ scalar
      let .point a := p.rep | none
      let .exponent k := s.rep | none
      let d ← wire steps fun d => .pointMul a k d
      return ⟨.point d, (.pointMul a k d) :: (p.rows ++ s.rows), p.bits ++ s.bits⟩
    | _, .jubjubAdd left right => do
      let p ← locate steps fuel Γ left
      let q ← locate steps fuel Γ right
      let .point a := p.rep | none
      let .point b := q.rep | none
      let d ← wire steps fun d => .pointAdd a b d
      return ⟨.point d, (.pointAdd a b d) :: (p.rows ++ q.rows), p.bits ++ q.bits⟩
    | _, .jubjubNeg point => do
      let p ← locate steps fuel Γ point
      let .point a := p.rep | none
      let d ← wire steps fun d => .pointNeg a d
      return ⟨.point d, .pointNeg a d :: p.rows, p.bits⟩
    | _, .jubjubFromCoordinates x y => do
      let p ← locate steps fuel Γ x
      let q ← locate steps fuel Γ y
      let .field a := p.rep | none
      let .field b := q.rep | none
      let d ← wire steps fun d => .fromCoordinates a b d
      let (u, v) ← wires steps fun u v => .intoCoordinates d u v
      return ⟨.point d, pointRows a b d u v ++ (p.rows ++ q.rows), p.bits ++ q.bits⟩
    | _, .jubjubCoordinate point index => do
      let p ← locate steps fuel Γ point
      let .point a := p.rep | none
      let (x, y) ← wires steps fun x y => .intoCoordinates a x y
      let rows := (.intoCoordinates a x y) :: p.rows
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
      let d ← wire steps fun d => .toBytes a d
      let (lo, hi) ← wires steps fun lo hi => .bytesIntoNatives d lo hi
      return ⟨.bytes (.reference hi) (.reference lo), (.bytesIntoNatives d lo hi) :: v.rows,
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
      let d ← differenceWire steps a b
      guard (Constraint.bits (.reference d) k ∈ steps)
      return ⟨.field (.reference d), (.bits (.reference d) k) :: (v.rows ++ u.rows),
        v.bits ++ u.bits⟩
    | _, .eq left right => do
      let v ← locate steps fuel Γ left
      let u ← locate steps fuel Γ right
      match v.rep, u.rep with
      | .field a, .field b =>
        let d ← wire steps fun d => .testEq a b d
        return ⟨.field (.reference d), v.rows ++ u.rows, .reference d :: (v.bits ++ u.bits)⟩
      | .point a, .point b =>
        let d ← wire steps fun d => .pointTest a b d
        return ⟨.field (.reference d), .pointTest a b d :: (v.rows ++ u.rows),
          .reference d :: (v.bits ++ u.bits)⟩
      | _, _ => none
    | _, .ult (m := m) (n := n) left right => do
      let v ← locate steps fuel Γ left
      let u ← locate steps fuel Γ right
      let .field a := v.rep | none
      let .field b := u.rep | none
      let width := Nat.log2 (max m n) + 1
      guard (within steps a width && within steps b width)
      let d ← wire steps fun d => .lessThan a b width d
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
    | _, .poseidon2 domain left right => do
      guard (domain < Field.modulus)
      let v ← locate steps fuel Γ left
      let u ← locate steps fuel Γ right
      let .field a := v.rep | none
      let .field b := u.rep | none
      let d ← wire steps fun d => .poseidon (.immediate (scalar domain)) a b d
      return ⟨.field (.reference d), .poseidon (.immediate (scalar domain)) a b d ::
        (v.rows ++ u.rows), v.bits ++ u.bits⟩
    | _, .select condition yes no => do
      let c ← locate steps fuel Γ condition
      let v ← locate steps fuel Γ yes
      let u ← locate steps fuel Γ no
      let .field g := c.rep | none
      let .field a := v.rep | none
      let .field b := u.rep | none
      return ⟨.field (← chosen steps g a b), c.rows ++ v.rows ++ u.rows,
        g :: (c.bits ++ v.bits ++ u.bits)⟩
    | _, other => locateBytes steps (fun x => locate steps fuel Γ x) fuel other

end OpenZeppelinPort.ConfidentialTokenNative
