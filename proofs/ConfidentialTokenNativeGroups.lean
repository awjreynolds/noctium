import proofs.ConfidentialTokenNativeCall
import proofs.ConfidentialTokenMintImpactGroups

/-! The public transcript groups of a plan and of a circuit.

The circuit publishes the ledger instructions of a call in its Impact rows. `tied` compares
each row with the operands of the plan item that it belongs to. Its meaning is that every
witness of the circuit publishes exactly the groups that the plan runs. -/
namespace OpenZeppelinPort.ConfidentialTokenNative

open Noctium Verification NativeRelation
open ConfidentialTokenMintImpactMachine
open ConfidentialTokenMintImpactPlan (Term Operation)
open ConfidentialTokenMintImpactExecution (Concrete evaluate instantiate aligned key fields valid)
open ConfidentialTokenMintImpactGroups (concreteGroups indexFields recordFields bytesFields push)
open ConfidentialTokenMintNativeMeaning (Witness impactFields impactSkip littleEndian)

/-! ### Groups of a plan -/

/-- One transcript group. An inactive group publishes zeros and records its width. -/
structure Group where
  skip : Option Nat
  fields : List Scalar
  deriving DecidableEq, Repr

def Op.widths : Op → List Nat
  | .base op => ConfidentialTokenMintImpactGroups.widths op
  | .drop _ keys => [4 * keys.length, 6, 1, 1]

/-- The instructions of an operation. `Rem` is opcode 0x19, as in onchain-vm at a2b3012. -/
def Op.groups (ctx : EvalContext) (env : EvalEnv) : Op → Option (List (List Scalar))
  | .base op => (instantiate ctx env op).map concreteGroups
  | .drop slot keys => do
    let values ← keys.mapM (key ctx env)
    let last ← values.getLast?
    return [indexFields slot Bool.true values.dropLast, push Bool.false (bytesFields last),
      [scalar 0x19], [scalar (0x90 + values.length)]]

def Item.groups (ctx : EvalContext) (env : EvalEnv) (item : Item) : Option (List Group) :=
  let live := (item.op.groups ctx env).map (·.map (⟨none, ·⟩))
  match item.guard with
  | none => live
  | some g => match evaluate ctx env g with
    | some (.bool Bool.true) => live
    | some (.bool Bool.false) =>
      some (item.op.widths.map fun n => ⟨some n, List.replicate n zero⟩)
    | _ => none

def itemsGroups (ctx : EvalContext) (env : EvalEnv) : List Item → Option (List Group)
  | [] => some []
  | item :: rest => return (← item.groups ctx env) ++ (← itemsGroups ctx env rest)

/-! ### Groups of a circuit -/

def stepGroup (w : Witness) : Step → Option Group
  | .base (.shared r) => do return ⟨← impactSkip w.native r, ← impactFields w.native r⟩
  | _ => none

def circuitGroups (w : Witness) (steps : List Step) : List Group := steps.filterMap (stepGroup w)

/-- An Impact row by its activity wire and its operands. -/
def impactRow : Step → Option (Operand × List Operand)
  | .base (.shared (.scalar (.impact g inputs))) => some (g, inputs)
  | .base (.shared (.guardedImpact g inputs)) => some (.reference g, inputs)
  | _ => none

def readRow (w : Witness) (r : Operand × List Operand) : Group :=
  if r.1.read w.native = one then ⟨none, r.2.map (·.read w.native)⟩
  else ⟨some r.2.length, List.replicate r.2.length zero⟩

theorem circuitGroups_rows (w : Witness) (steps : List Step) :
    circuitGroups w steps = (steps.filterMap impactRow).map (readRow w) := by
  rw [List.map_filterMap]
  unfold circuitGroups
  congr 1
  funext step
  rcases step with (row | _ | _ | _) | _ <;> try rfl
  cases row with
  | guardedImpact g inputs =>
    by_cases active : w.native g = one <;>
      simp [stepGroup, impactSkip, impactFields, impactRow, readRow, Operand.read, active]
  | scalar i =>
    cases i <;> try rfl
    rename_i g inputs
    by_cases active : g.read w.native = one <;>
      simp [stepGroup, impactSkip, impactFields, impactRow, readRow, active]
  | _ => rfl

/-! ### The comparison -/

/-- One field of an instruction, by the wires that carry it. -/
inductive Part where
  | operand (a : Operand)
  /-- A Boolean that the circuit normalizes before it publishes it. -/
  | flag (a : Operand)
  | coordinate (point : String) (second : _root_.Bool)
  /-- The field difference of two wires. -/
  | difference (a b : Operand)
  deriving DecidableEq, Repr

def Part.read (w : Witness) : Part → Scalar
  | .operand a => a.read w.native
  | .flag a => if a.read w.native = one then one else zero
  | .coordinate p second => scalar (if second then (w.point p).2 else (w.point p).1)
  | .difference a b => scalar ((a.read w.native).val +
      (scalar (Field.modulus - (b.read w.native).val)).val)

abbrev lit (n : Nat) : Part := .operand (.immediate (scalar n))

def fieldTag : Nat := Field.modulus - 2

def tagOf : ConfidentialTokenMintImpactPlan.Alignment → Option Nat
  | .field => some fieldTag
  | .bytes width => some width
  | .bit | .bytes32 | .u64 => none

/-- The published fields of one aligned term. A Boolean needs its own constraint row, and
the low limb of an address needs its range row. -/
def limbs (steps : List Step) (Γ : Symbols) :
    ConfidentialTokenMintImpactPlan.Alignment → Term → Option (List Part)
  | .bytes32, .ref x => match Γ.lookup x with
    | some (.bytes 32, .bytes hi lo) =>
      if instr (.bits lo 248) ∈ steps then some [lit 1, lit 32, .operand hi, .operand lo]
      else none
    | _ => none
  | .field, .ref x => match Γ.lookup x with
    | some (.native, .field a) => some [lit 1, lit fieldTag, .operand a]
    | _ => none
  | alignment, .field n => (tagOf alignment).map fun tag => [lit 1, lit tag, lit n]
  | .field, .coordinate i (.ref x) => match Γ.lookup x with
    | some (.jubjubPoint, .point p) =>
      if i < 2 then some [lit 1, lit fieldTag, .coordinate p (i == 1)] else none
    | _ => none
  | alignment, .cast .native (.ref x) =>
    (tagOf alignment).bind fun tag => match Γ.lookup x with
      | some (.uint _, .field a) => some [lit 1, lit tag, .operand a]
      | some (.bool, .field a) => some [lit 1, lit tag, .flag a]
      | _ => none
  | alignment, .cast .native (.usub _ (.ref x) (.ref y)) =>
    (tagOf alignment).bind fun tag => match Γ.lookup x, Γ.lookup y with
      | some (.uint _, .field a), some (.uint _, .field b) =>
        some [lit 1, lit tag, .difference a b]
      | _, _ => none
  | .bit, .ref x => match Γ.lookup x with
    | some (.bool, .field a) => some [lit 1, lit 1, .flag a]
    | _ => none
  | .u64, .ref x => match Γ.lookup x with
    | some (.uint _, .field a) => some [lit 1, lit 8, .operand a]
    | _ => none
  | .u64, .uint _ n => some [lit 1, lit 8, lit n]
  | _, _ => none

def recordParts (Γ : Symbols) (args : List Term) : Option (List Part) := do
  let values ← args.mapM fun t => match t with
    | .field n => some (lit n)
    | .ref x => match Γ.lookup x with
      | some (.native, .field a) => some (Part.operand a)
      | _ => none
    | _ => none
  return lit values.length :: List.replicate values.length (lit fieldTag) ++ values

def indexParts (slot : Nat) (path : _root_.Bool) (keys : List (List Part)) : List Part :=
  [lit ((if path then 0x70 else 0x50) + keys.length), lit 1, lit 1, lit slot] ++
    keys.flatten

def pushParts (storage : _root_.Bool) (parts : List Part) : List Part :=
  lit (if storage then 0x11 else 0x10) :: lit 1 :: parts

/-- The instructions of an operation over the circuit's wires. -/
def Op.parts (steps : List Step) (Γ : Symbols) : Op → Option (List (List Part))
  | .drop slot keys => do
    let values ← keys.mapM (limbs steps Γ .bytes32)
    let last ← values.getLast?
    return [indexParts slot Bool.true values.dropLast, pushParts Bool.false last,
      [lit 0x19], [lit (0x90 + values.length)]]
  | .base op => match op with
    | .dup => some [[lit 0x30]]
    | .index slot path => some [indexParts slot path []]
    | .indexPath slot path keys => do
      return [indexParts slot path (← keys.mapM (limbs steps Γ .bytes32))]
    | .push storage alignment t => return [pushParts storage (← limbs steps Γ alignment t)]
    | .popeq alignment t => return [lit 0x0c :: (← limbs steps Γ alignment t)]
    | .pushFields storage _ args => return [pushParts storage (← recordParts Γ args)]
    | .popeqFields _ args => return [lit 0x0c :: (← recordParts Γ args)]
    | .member => some [[lit 0x18]]
    | .newMap => some [[lit 0x05]]
    | .insert depth => some [[lit (0x90 + depth)]]
    | .addImmediate amount => some [[lit 0x0e, lit amount]]
    | .listReset slot keys => do
      let values ← keys.mapM (limbs steps Γ .bytes32)
      let last ← values.getLast?
      return [indexParts slot Bool.true values.dropLast, pushParts Bool.false last,
        [0x11, 51, 0, 0, 1, 1, 8, 0].map lit, [lit (0x91 + values.length)]]
    | .listPushFront slot keys _ args => do
      let values ← keys.mapM (limbs steps Γ .bytes32)
      let fields ← recordParts Γ args
      let swap := [lit 0x40]
      let position (n : Nat) := pushParts Bool.false [lit 1, lit 1, lit n]
      return [indexParts slot Bool.true values, [lit 0x30], [lit 0x50, lit 1, lit 1, lit 2],
        [lit 0x0e, lit 1], [lit 0x11, lit 51, lit 1] ++ fields ++ [lit 0, lit 0], swap,
        position 2, swap, [lit 0x91], swap, position 1, swap, [lit (0x92 + values.length)]]

/-- The wire carries the field whenever the row is active. A guarded key goes through a
selection that is zero when the row is inactive. -/
def carries (steps : List Step) (g : Operand) (part : Part) (wire : Operand) : _root_.Bool :=
  match part with
  | .operand a => a = wire || steps.any fun step => match step with
    | .base (.shared (.scalar (.select g' a' _ d))) => g' = g && a' = a && .reference d = wire
    | _ => Bool.false
  | .flag a => (a = wire && steps.contains (instr (.boolean a))) ||
    steps.any fun step => match step with
      | .base (.shared (.scalar (.select a' yes no d))) =>
        a' = a && yes = .immediate one && no = .immediate zero && .reference d = wire
      | _ => Bool.false
  | .coordinate p second => steps.any fun step => match step with
    | .base (.shared (.intoCoordinates p' x y)) =>
      p' = p && .reference (if second then y else x) = wire
    | _ => Bool.false
  | .difference a b => steps.any fun step => match step with
    | .base (.shared (.scalar (.add a' (.reference n) d))) =>
      a' = a && .reference d = wire && steps.contains (instr (.neg b n))
    | _ => Bool.false

/-- A condition that compares one Boolean name with a constant. The emitted form of a
conditional write tests a constant activity first. -/
def comparison : Term → Option (String × _root_.Bool)
  | .eq (.ref x) (.bool b) => some (x, b)
  | .bind n (.bool Bool.true) (.select (.ref m) (.eq (.ref x) (.bool b)) (.bool Bool.false)) =>
    if m = n ∧ x ≠ n then some (x, b) else none
  | _ => none

/-- The wire tests the Boolean, possibly through a selection with a constant condition. -/
def tests (steps : List Step) (a : Operand) (b : _root_.Bool) (g : Operand) : _root_.Bool :=
  let direct (g : Operand) := match g with
    | .reference d => steps.contains (instr (.testEq a (.immediate (bit b)) d))
    | .immediate _ => Bool.false
  direct g || steps.any fun step => match step with
    | .base (.shared (.scalar (.select c yes no d))) =>
      c = .immediate one && no = .immediate zero && .reference d = g && direct yes
    | _ => Bool.false

/-- The row is active exactly when the plan item is. -/
def activates (steps : List Step) (Γ : Symbols) (g : Operand) : Option Term → _root_.Bool
  | none => g = .immediate one
  | some t => match comparison t with
    | some (x, b) => match Γ.lookup x with
      | some (.bool, .field a) => steps.contains (instr (.boolean a)) && tests steps a b g
      | _ => Bool.false
    | none => Bool.false

def fits (steps : List Step) (Γ : Symbols) (item : Item) (parts : List Part)
    (r : Operand × List Operand) : _root_.Bool :=
  activates steps Γ r.1 item.guard && parts.length = r.2.length &&
    (parts.zip r.2).all fun (part, wire) => carries steps r.1 part wire

/-- Each item owns the next Impact rows of the circuit, and no row is left over. -/
def tied (steps : List Step) (Γ : Symbols) :
    List Item → List (Operand × List Operand) → _root_.Bool
  | [], rows => rows.isEmpty
  | item :: rest, rows => match item.op.parts steps Γ with
    | none => Bool.false
    | some groups => item.op.widths = groups.map List.length &&
      (rows.take groups.length).length = groups.length &&
      ((groups.zip rows).all fun (parts, r) => fits steps Γ item parts r) &&
      tied steps Γ rest (rows.drop groups.length)

/-! ### Its meaning -/

variable {ctx : EvalContext} {hash : Hash} {w : Witness} {steps : List Step} {Γ : Symbols}

private theorem ref_value {x : String} {ty : Ty} {rep : Rep} {v : Value}
    (found : Γ.lookup x = some (ty, rep))
    (value : evaluate ctx (host w Γ) (.ref x) = some v) :
    v = rep.value w ty ∧ valid ctx v = Bool.true := by
  rw [evaluate, host_hosts w Γ _ _ _ found, Option.bind_some] at value
  unfold ConfidentialTokenMintImpactExecution.validated at value
  split at value
  · rename_i ok; cases value; exact ⟨rfl, ok⟩
  · cases value

/-- The fields of an address are those of its limb wires. -/
private theorem bytes_read {x : String} {parts : List Part} {bs : List Nat}
    (holds : ∀ step ∈ steps, Holds ctx hash w step)
    (found : limbs steps Γ .bytes32 (.ref x) = some parts)
    (value : evaluate ctx (host w Γ) (.ref x) = some (.bytes 32 bs)) :
    bytesFields bs = parts.map (·.read w) := by
  rw [limbs] at found
  split at found <;> try contradiction
  rename_i hi lo at_
  rw [Option.ite_none_right_eq_some] at found
  obtain ⟨range, found⟩ := found
  cases found
  obtain ⟨eq, _⟩ := ref_value at_ value
  have eq : bs = littleEndian (lo.read w.native).val 31 ++ [(hi.read w.native).val] := by
    cases eq; rfl
  have small : (lo.read w.native).val < 2 ^ 248 := holds _ range
  have len : (littleEndian (lo.read w.native).val 31).length = 31 := by simp [littleEndian]
  subst eq
  unfold bytesFields
  rw [List.take_left' len, List.drop_left' len, value_littleEndian _ _ small, scalar_val]
  simp only [NativeRelationJson.littleEndianValue, Nat.mul_zero, Nat.add_zero, scalar_val]
  rfl

private theorem key_value {t : Term} {bs : List Nat} {env : EvalEnv}
    (found : key ctx env t = some bs) : evaluate ctx env t = some (.bytes 32 bs) := by
  unfold key at found
  obtain ⟨v, value, found⟩ := Option.bind_eq_some_iff.mp found
  split at found <;> cases found
  exact value

private theorem limbs_ref {t : Term} {parts : List Part}
    (found : limbs steps Γ .bytes32 t = some parts) : ∃ x, t = .ref x := by
  unfold limbs at found
  split at found <;> first | exact ⟨_, rfl⟩ | contradiction

private theorem key_read {t : Term} {parts : List Part} {bs : List Nat}
    (holds : ∀ step ∈ steps, Holds ctx hash w step)
    (found : limbs steps Γ .bytes32 t = some parts)
    (value : key ctx (host w Γ) t = some bs) : bytesFields bs = parts.map (·.read w) := by
  obtain ⟨x, rfl⟩ := limbs_ref found
  exact bytes_read holds found (key_value value)

private theorem keys_read {ts : List Term} {parts : List (List Part)} {values : List (List Nat)}
    (holds : ∀ step ∈ steps, Holds ctx hash w step)
    (found : ts.mapM (limbs steps Γ .bytes32) = some parts)
    (value : ts.mapM (key ctx (host w Γ)) = some values) :
    values.map bytesFields = parts.map (·.map (·.read w)) := by
  induction ts generalizing parts values with
  | nil => cases found; cases value; rfl
  | cons t ts ih =>
    rw [List.mapM_cons] at found value
    obtain ⟨p, one_, found⟩ := Option.bind_eq_some_iff.mp found
    obtain ⟨ps, more, found⟩ := Option.bind_eq_some_iff.mp found
    obtain ⟨b, first, value⟩ := Option.bind_eq_some_iff.mp value
    obtain ⟨bs, others, value⟩ := Option.bind_eq_some_iff.mp value
    cases found; cases value
    rw [List.map_cons, List.map_cons, key_read holds one_ first, ih more others]

/-- A pushed or compared value, by its alignment and value fields. -/
private def framed (storage : Option _root_.Bool) (fields : List Scalar) : List Scalar :=
  match storage with
  | none => scalar 0x0c :: fields
  | some flag => push flag fields

private theorem native_cell {storage : Option _root_.Bool} {n tag : Nat} {c : Concrete}
    {alignment : ConfidentialTokenMintImpactPlan.Alignment} (tagged : tagOf alignment = some tag)
    (made : aligned storage alignment (.native n) = some c) :
    concreteGroups c = [framed storage [one, scalar tag, scalar n]] := by
  cases alignment <;> cases tagged
  · cases storage <;> cases made <;> rfl
  · unfold aligned at made
    dsimp only at made
    split at made <;> cases made
    cases storage <;> rfl

private theorem bool_cell {storage : Option _root_.Bool} {b : _root_.Bool} {c : Concrete}
    (made : aligned storage .bit (.bool b) = some c) :
    concreteGroups c = [framed storage [one, one, if b then one else zero]] := by
  cases storage <;> cases made <;> cases b <;> rfl

private theorem number_cell {storage : Option _root_.Bool} {maximum n : Nat} {c : Concrete}
    (made : aligned storage .u64 (.uint maximum n) = some c) :
    concreteGroups c = [framed storage [one, scalar 8, scalar n]] := by
  unfold aligned at made
  dsimp only at made
  split at made <;> cases made
  cases storage <;> rfl

private theorem cast_value {t : Term} {v : Value} {env : EvalEnv}
    (value : evaluate ctx env (.cast .native t) = some v) : ∃ u n,
      evaluate ctx env t = some u ∧ ImpactScalarPrimitives.scalarNumber? u = some n ∧
        v = .native n := by
  rw [evaluate] at value
  obtain ⟨u, at_, value⟩ := Option.bind_eq_some_iff.mp value
  unfold ImpactScalarPrimitives.cast at value
  obtain ⟨_, _, value⟩ := Option.bind_eq_some_iff.mp value
  obtain ⟨n, number, value⟩ := Option.bind_eq_some_iff.mp value
  unfold ImpactScalarPrimitives.nativeLiteral at value
  dsimp only at value
  rw [Option.ite_none_right_eq_some] at value
  exact ⟨u, n, at_, number, (Option.some.inj value.2).symm⟩

/-- A subtraction that runs on the host has the field difference as its value. -/
private theorem difference_value {modulus maximum p q : Nat} {m n : Nat} {u : Value} {r : Nat}
    (value : ImpactScalarPrimitives.unsignedBinary modulus maximum .sub (.uint m p) (.uint n q) =
      some u) (number : ImpactScalarPrimitives.scalarNumber? u = some r)
    (small : q < Field.modulus) :
    scalar r = scalar (p + (scalar (Field.modulus - q)).val) := by
  unfold ImpactScalarPrimitives.unsignedBinary at value
  iterate 5 obtain ⟨_, _, value⟩ := Option.bind_eq_some_iff.mp value
  dsimp only at value
  split at value
  · cases value
  obtain ⟨d, ran, value⟩ := Option.bind_eq_some_iff.mp value
  iterate 2 obtain ⟨_, _, value⟩ := Option.bind_eq_some_iff.mp value
  cases ran
  cases value
  cases number
  apply Fin.ext
  change (p - q) % Field.modulus = (p + (Field.modulus - q) % Field.modulus) % Field.modulus
  rw [Nat.add_mod_mod, show p + (Field.modulus - q) = p - q + Field.modulus by omega,
    Nat.add_mod_right]

private theorem cell_read {storage : Option _root_.Bool} {t : Term} {parts : List Part}
    {alignment : ConfidentialTokenMintImpactPlan.Alignment} {v : Value} {c : Concrete}
    (holds : ∀ step ∈ steps, Holds ctx hash w step)
    (found : limbs steps Γ alignment t = some parts)
    (value : evaluate ctx (host w Γ) t = some v) (made : aligned storage alignment v = some c) :
    concreteGroups c = [framed storage (parts.map (·.read w))] := by
  unfold limbs at found
  split at found
  · have address : ∃ bs, v = .bytes 32 bs := by
      unfold aligned at made
      dsimp only at made
      split at made <;> first | contradiction | exact ⟨_, rfl⟩
    obtain ⟨bs, rfl⟩ := address
    have := bytes_read (steps := steps) holds (by rw [limbs]; exact found) value
    cases storage <;> cases made <;> simp only [concreteGroups, framed, this]
  · split at found <;> cases found
    rename_i at_
    rw [(ref_value at_ value).1] at made
    rw [native_cell rfl made]
    simp only [List.map_cons, List.map_nil, Part.read, Operand.read, scalar_val]; rfl
  · obtain ⟨tag, tagged, rfl⟩ := Option.map_eq_some_iff.mp found
    rw [evaluate, ImpactScalarPrimitives.nativeLiteral, Option.ite_none_right_eq_some] at value
    rw [← Option.some.inj value.2] at made
    rw [native_cell tagged made]; rfl
  · split at found <;> try contradiction
    rename_i at_
    rw [Option.ite_none_right_eq_some] at found
    cases found.2
    rw [evaluate] at value
    obtain ⟨u, point, value⟩ := Option.bind_eq_some_iff.mp value
    cases (ref_value at_ point).1
    dsimp only [Rep.value] at value
    split at value <;> cases value <;> rw [native_cell rfl made] <;> rfl
  · obtain ⟨tag, tagged, found⟩ := Option.bind_eq_some_iff.mp found
    split at found <;> cases found
    all_goals
      rename_i a at_
      obtain ⟨u, n, inner, number, rfl⟩ := cast_value value
      rw [(ref_value at_ inner).1] at number
      cases number
      rw [native_cell tagged made]
    · simp only [List.map_cons, List.map_nil, Part.read, Operand.read, scalar_val]; rfl
    · by_cases on : a.read w.native = one <;> simp only [List.map_cons, List.map_nil, Part.read,
        on, decide_true, decide_false, ite_true, ite_false, Bool.false_eq_true] <;> rfl
  · obtain ⟨tag, tagged, found⟩ := Option.bind_eq_some_iff.mp found
    split at found <;> cases found
    rename_i at_ at_'
    obtain ⟨u, n, inner, number, rfl⟩ := cast_value value
    rw [evaluate] at inner
    obtain ⟨p, left, inner⟩ := Option.bind_eq_some_iff.mp inner
    obtain ⟨q, right, inner⟩ := Option.bind_eq_some_iff.mp inner
    rw [(ref_value at_ left).1, (ref_value at_' right).1] at inner
    rw [native_cell tagged made, difference_value inner number (Fin.isLt _)]
    rfl
  · split at found <;> cases found
    rename_i a at_
    rw [(ref_value at_ value).1] at made
    rw [bool_cell made]
    by_cases on : a.read w.native = one <;> simp only [List.map_cons, List.map_nil, Part.read,
      on, decide_true, decide_false, ite_true, ite_false, Bool.false_eq_true] <;> rfl
  · split at found <;> cases found
    rename_i at_
    rw [(ref_value at_ value).1] at made
    rw [number_cell made]
    simp only [List.map_cons, List.map_nil, Part.read, Operand.read, scalar_val]; rfl
  · cases found
    rw [evaluate, ImpactScalarPrimitives.uintLiteral, Option.ite_none_right_eq_some] at value
    rw [← Option.some.inj value.2] at made
    rw [number_cell made]; rfl
  · cases found

private theorem record_read {kind : ConfidentialTokenMintImpactPlan.RecordKind}
    {args : List Term} {parts : List Part} {values : List Scalar}
    (found : recordParts Γ args = some parts)
    (value : fields ctx (host w Γ) kind args = some values) :
    recordFields values = parts.map (·.read w) := by
  obtain ⟨ps, each, made⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨_, size, got⟩ := Option.bind_eq_some_iff.mp value
  clear found value size
  cases made
  suffices values = ps.map (·.read w) by
    subst this
    simp [recordFields, Part.read, Operand.read, fieldTag]
  induction args generalizing ps values with
  | nil => cases each; cases got; rfl
  | cons t ts ih =>
    rw [List.mapM_cons] at each got
    obtain ⟨p, one_, each⟩ := Option.bind_eq_some_iff.mp each
    obtain ⟨rest, more, each⟩ := Option.bind_eq_some_iff.mp each
    obtain ⟨n, first, got⟩ := Option.bind_eq_some_iff.mp got
    obtain ⟨ns, others, got⟩ := Option.bind_eq_some_iff.mp got
    cases each; cases got
    rw [List.map_cons, ← ih _ more others]
    congr 1
    split at one_ <;> try contradiction
    · cases one_
      obtain ⟨u, of_, first⟩ := Option.bind_eq_some_iff.mp first
      rw [evaluate, ImpactScalarPrimitives.nativeLiteral, Option.ite_none_right_eq_some] at of_
      cases of_.2
      cases first
      rfl
    split at one_ <;> try contradiction
    rename_i at_
    cases one_
    obtain ⟨u, of_, first⟩ := Option.bind_eq_some_iff.mp first
    rw [(ref_value at_ of_).1] at first
    cases first
    exact scalar_val _

private theorem index_read {slot : Nat} {path : _root_.Bool} {keys : List (List Part)}
    {values : List (List Nat)}
    (same : values.map bytesFields = keys.map (·.map (·.read w))) :
    indexFields slot path values = (indexParts slot path keys).map (·.read w) := by
  have size : values.length = keys.length := by simpa using congrArg List.length same
  have flat : values.flatMap bytesFields = keys.flatten.map (·.read w) := by
    rw [List.flatMap_def, same, List.map_flatten]
  unfold indexFields indexParts
  rw [List.map_append, flat, size]
  rfl

private theorem last_read {keys : List (List Part)} {values : List (List Nat)}
    {parts : List Part} {bs : List Nat}
    (same : values.map bytesFields = keys.map (·.map (·.read w)))
    (last : keys.getLast? = some parts) (value : values.getLast? = some bs) :
    bytesFields bs = parts.map (·.read w) := by
  have := congrArg List.getLast? same
  rw [List.getLast?_map, List.getLast?_map, last, value] at this
  exact Option.some.inj this

/-- The compared wires carry the fields of the instructions that the plan runs. -/
private theorem parts_read {o : Op} {parts : List (List Part)} {groups : List (List Scalar)}
    (holds : ∀ step ∈ steps, Holds ctx hash w step)
    (found : o.parts steps Γ = some parts) (value : o.groups ctx (host w Γ) = some groups) :
    groups = parts.map (·.map (·.read w)) := by
  cases o with
  | drop slot keys =>
    obtain ⟨ps, each, found⟩ := Option.bind_eq_some_iff.mp found
    obtain ⟨p, last, found⟩ := Option.bind_eq_some_iff.mp found
    obtain ⟨vs, values, value⟩ := Option.bind_eq_some_iff.mp value
    obtain ⟨v, final, value⟩ := Option.bind_eq_some_iff.mp value
    cases found; cases value
    have same := keys_read holds each values
    have size : vs.length = ps.length := by simpa using congrArg List.length same
    rw [index_read (keys := ps.dropLast) (by rw [List.map_dropLast, same, List.map_dropLast]),
      last_read same last final, size]
    rfl
  | base op =>
    obtain ⟨c, made, value⟩ := Option.map_eq_some_iff.mp value
    subst value
    cases op with
    | dup => cases found; cases made; rfl
    | «member» => cases found; cases made; rfl
    | newMap => cases found; cases made; rfl
    | «insert» depth => cases found; cases made; rfl
    | addImmediate amount => cases found; cases made; rfl
    | index slot path => cases found; cases made; rfl
    | indexPath slot path keys =>
      obtain ⟨ps, each, found⟩ := Option.bind_eq_some_iff.mp found
      obtain ⟨vs, values, made⟩ := Option.bind_eq_some_iff.mp made
      cases found; cases made
      simp only [concreteGroups, index_read (keys_read holds each values)]
      rfl
    | push storage alignment t =>
      obtain ⟨ps, each, found⟩ := Option.bind_eq_some_iff.mp found
      obtain ⟨v, at_, made⟩ := Option.bind_eq_some_iff.mp made
      cases found
      rw [cell_read holds each at_ made]
      rfl
    | popeq alignment t =>
      obtain ⟨ps, each, found⟩ := Option.bind_eq_some_iff.mp found
      obtain ⟨v, at_, made⟩ := Option.bind_eq_some_iff.mp made
      cases found
      rw [cell_read holds each at_ made]
      rfl
    | pushFields storage kind args =>
      obtain ⟨ps, each, found⟩ := Option.bind_eq_some_iff.mp found
      obtain ⟨vs, values, made⟩ := Option.bind_eq_some_iff.mp made
      cases found; cases made
      simp only [concreteGroups, record_read each values]
      rfl
    | popeqFields kind args =>
      obtain ⟨ps, each, found⟩ := Option.bind_eq_some_iff.mp found
      obtain ⟨vs, values, made⟩ := Option.bind_eq_some_iff.mp made
      cases found; cases made
      simp only [concreteGroups, record_read each values]
      rfl
    | listReset slot keys =>
      obtain ⟨ps, each, found⟩ := Option.bind_eq_some_iff.mp found
      obtain ⟨p, last, found⟩ := Option.bind_eq_some_iff.mp found
      obtain ⟨vs, values, made⟩ := Option.bind_eq_some_iff.mp made
      cases found; cases made
      have same := keys_read holds each values
      have size : vs.length = ps.length := by simpa using congrArg List.length same
      obtain ⟨v, final⟩ : ∃ v, vs.getLast? = some v := by
        cases final : vs.getLast? with
        | some v => exact ⟨v, rfl⟩
        | none =>
          rw [List.getLast?_eq_none_iff.mp final] at size
          rw [List.eq_nil_of_length_eq_zero size.symm] at last
          cases last
      simp only [concreteGroups, final]
      rw [index_read (keys := ps.dropLast) (by rw [List.map_dropLast, same, List.map_dropLast]),
        last_read same last final, size]
      rfl
    | listPushFront slot keys kind args =>
      obtain ⟨ps, each, found⟩ := Option.bind_eq_some_iff.mp found
      obtain ⟨fs, given, found⟩ := Option.bind_eq_some_iff.mp found
      obtain ⟨vs, values, made⟩ := Option.bind_eq_some_iff.mp made
      obtain ⟨ns, fields, made⟩ := Option.bind_eq_some_iff.mp made
      cases found; cases made
      have same := keys_read holds each values
      have size : vs.length = ps.length := by simpa using congrArg List.length same
      simp only [concreteGroups]
      rw [index_read same, record_read given fields, size]
      simp only [List.map_cons, List.map_append, List.map_nil]
      rfl

private theorem carries_read {g : Operand} {part : Part} {wire : Operand}
    (holds : ∀ step ∈ steps, Holds ctx hash w step)
    (carried : carries steps g part wire = Bool.true) (active : g.read w.native = one) :
    wire.read w.native = part.read w := by
  have defined {step : Step} (inside : step ∈ steps) := defines_of_holds (holds step inside)
  cases part with
  | operand a =>
    simp only [carries, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true] at carried
    rcases carried with rfl | ⟨step, inside, carried⟩
    · rfl
    · split at carried <;> try contradiction
      simp only [Bool.and_eq_true, decide_eq_true_eq] at carried
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := carried
      exact (defined inside _ (List.mem_singleton_self _)).trans (ite_eq_left active)
  | flag a =>
    simp only [carries, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true,
      List.contains_iff_mem] at carried
    rcases carried with ⟨rfl, inside⟩ | ⟨step, inside, carried⟩
    · have row : a.read w.native = zero ∨ a.read w.native = one := holds _ inside
      rcases row with value | value <;> simp only [Part.read, value] <;> rfl
    · split at carried <;> try contradiction
      simp only [Bool.and_eq_true, decide_eq_true_eq] at carried
      obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩ := carried
      exact defined inside _ (List.mem_singleton_self _)
  | coordinate p second =>
    simp only [carries, List.any_eq_true] at carried
    obtain ⟨step, inside, carried⟩ := carried
    split at carried <;> try contradiction
    simp only [Bool.and_eq_true, decide_eq_true_eq] at carried
    obtain ⟨rfl, rfl⟩ := carried
    have both := defined inside
    cases second
    · exact both _ (List.mem_cons_self ..)
    · exact both _ (List.mem_cons_of_mem _ (List.mem_singleton_self _))
  | difference a b =>
    simp only [carries, List.any_eq_true] at carried
    obtain ⟨step, inside, carried⟩ := carried
    split at carried <;> try contradiction
    rename_i n d
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem] at carried
    obtain ⟨⟨rfl, rfl⟩, negated⟩ := carried
    have opposite : w.native n = _ := defined negated _ (List.mem_singleton_self _)
    have sum : w.native d = _ := defined inside _ (List.mem_singleton_self _)
    change w.native d = _
    rw [sum]
    simp only [Operand.read, opposite, Part.read]

private theorem equal_bool {modulus : Nat} {a : Value} {b r : _root_.Bool}
    (same : ImpactScalarPrimitives.equal modulus a (.bool b) = some (.bool r)) :
    ∃ v, a = .bool v ∧ r = (v == b) := by
  unfold ImpactScalarPrimitives.equal at same
  iterate 5 obtain ⟨_, _, same⟩ := Option.bind_eq_some_iff.mp same
  split at same <;> simp_all

private theorem select_live {modulus : Nat} {a : Value} {r : _root_.Bool}
    (same : ImpactScalarPrimitives.select modulus (.bool Bool.true) a (.bool Bool.false) =
      some (.bool r)) : a = .bool r := by
  unfold ImpactScalarPrimitives.select at same
  iterate 5 obtain ⟨_, _, same⟩ := Option.bind_eq_some_iff.mp same
  obtain ⟨_, _, same⟩ := Option.bind_eq_some_iff.mp same
  exact Option.some.inj same

private theorem comparison_value {t : Term} {x : String} {b active : _root_.Bool}
    {env : EvalEnv} (found : comparison t = some (x, b))
    (value : evaluate ctx env t = some (.bool active)) :
    ∃ v, evaluate ctx env (.ref x) = some (.bool v) ∧ active = (v == b) := by
  have simple {env : EvalEnv} {active : _root_.Bool}
      (value : evaluate ctx env (.eq (.ref x) (.bool b)) = some (.bool active)) :
      ∃ v, evaluate ctx env (.ref x) = some (.bool v) ∧ active = (v == b) := by
    rw [evaluate] at value
    obtain ⟨u, at_, value⟩ := Option.bind_eq_some_iff.mp value
    obtain ⟨v, rfl, same⟩ := equal_bool value
    exact ⟨v, at_, same⟩
  unfold comparison at found
  split at found
  · cases found; exact simple value
  · rename_i n m y c
    rw [Option.ite_none_right_eq_some] at found
    obtain ⟨⟨rfl, other⟩, found⟩ := found
    cases found
    rw [evaluate] at value
    change evaluate ctx ((m, .bool Bool.true) :: env) _ = _ at value
    rw [evaluate] at value
    obtain ⟨u, name, value⟩ := Option.bind_eq_some_iff.mp value
    have : u = .bool Bool.true := by
      rw [evaluate, List.lookup_cons, beq_self_eq_true] at name
      exact (Option.some.inj name).symm
    subst this
    obtain ⟨p, yes, value⟩ := Option.bind_eq_some_iff.mp value
    obtain ⟨q, no, value⟩ := Option.bind_eq_some_iff.mp value
    cases no
    have live : p = .bool active := by
      split at value
      · contradiction
      · exact select_live value
    subst live
    obtain ⟨v, at_, same⟩ := simple yes
    refine ⟨v, ?_, same⟩
    rw [evaluate, List.lookup_cons, beq_false_of_ne other] at at_
    rwa [evaluate]
  · cases found

private theorem tests_read {a g : Operand} {b : _root_.Bool}
    (holds : ∀ step ∈ steps, Holds ctx hash w step)
    (boolean : instr (.boolean a) ∈ steps) (tested : tests steps a b g = Bool.true) :
    g.read w.native = one ↔ (decide (a.read w.native = one) == b) = Bool.true := by
  have defined {step : Step} (inside : step ∈ steps) := defines_of_holds (holds step inside)
  have direct {d : String} (inside : instr (.testEq a (.immediate (bit b)) d) ∈ steps) :
      w.native d = one ↔ (decide (a.read w.native = one) == b) = Bool.true := by
    have value : w.native d = bit (decide (a.read w.native = bit b)) :=
      defined inside _ (List.mem_singleton_self _)
    have row : a.read w.native = zero ∨ a.read w.native = one := holds _ boolean
    rw [value]
    rcases row with row | row <;> rw [row] <;> cases b <;> decide
  have near {g : Operand} (tested : (match g with
      | .reference d => steps.contains (instr (.testEq a (.immediate (bit b)) d))
      | .immediate _ => Bool.false) = Bool.true) :
      g.read w.native = one ↔ (decide (a.read w.native = one) == b) = Bool.true := by
    split at tested <;> try contradiction
    exact direct (List.contains_iff_mem.mp tested)
  unfold tests at tested
  dsimp only at tested
  rw [Bool.or_eq_true, List.any_eq_true] at tested
  rcases tested with tested | ⟨step, inside, tested⟩
  · exact near tested
  · split at tested <;> try contradiction
    simp only [Bool.and_eq_true, decide_eq_true_eq] at tested
    obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, tested⟩ := tested
    have value : w.native _ = if one = one then _ else _ :=
      defined inside _ (List.mem_singleton_self _)
    rw [ite_eq_left rfl] at value
    rw [← near tested]
    exact iff_of_eq (congrArg (· = one) value)

private theorem activates_read {g : Operand} {t : Term} {active : _root_.Bool}
    (holds : ∀ step ∈ steps, Holds ctx hash w step)
    (matched : activates steps Γ g (some t) = Bool.true)
    (value : evaluate ctx (host w Γ) t = some (.bool active)) :
    g.read w.native = one ↔ active = Bool.true := by
  unfold activates at matched
  dsimp only at matched
  split at matched <;> try contradiction
  rename_i x b compared
  split at matched <;> try contradiction
  rename_i a at_
  rw [Bool.and_eq_true, List.contains_iff_mem] at matched
  obtain ⟨v, of_, rfl⟩ := comparison_value compared value
  cases (ref_value at_ of_).1
  exact tests_read holds matched.1 matched.2

private theorem row_active {item : Item} {parts : List Part} {r : Operand × List Operand}
    (holds : ∀ step ∈ steps, Holds ctx hash w step)
    (matched : fits steps Γ item parts r = Bool.true) (active : r.1.read w.native = one) :
    readRow w r = ⟨none, parts.map (·.read w)⟩ := by
  simp only [fits, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at matched
  obtain ⟨⟨_, size⟩, each⟩ := matched
  rw [readRow, ite_eq_left active]
  congr 1
  obtain ⟨g, wires⟩ := r
  dsimp only at *
  induction parts generalizing wires with
  | nil => cases wires <;> first | rfl | cases size
  | cons part parts ih =>
    cases wires with
    | nil => cases size
    | cons wire wires =>
      rw [List.zip_cons_cons, List.forall_mem_cons] at each
      rw [List.map_cons, List.map_cons, carries_read holds each.1 active,
        ih wires each.2 (Nat.succ.inj size)]

private theorem row_inactive {item : Item} {parts : List Part} {r : Operand × List Operand}
    (matched : fits steps Γ item parts r = Bool.true) (inactive : ¬r.1.read w.native = one) :
    readRow w r = ⟨some parts.length, List.replicate parts.length zero⟩ := by
  simp only [fits, Bool.and_eq_true, decide_eq_true_eq] at matched
  rw [readRow, ite_eq_right inactive, matched.1.2]

private theorem rows_read {groups : List (List Part)}
    {rows : List (Operand × List Operand)} {make : List Part → Group}
    (size : (rows.take groups.length).length = groups.length)
    (each : ∀ parts r, (parts, r) ∈ groups.zip rows → readRow w r = make parts) :
    (rows.take groups.length).map (readRow w) = groups.map make := by
  induction groups generalizing rows with
  | nil => rfl
  | cons parts groups ih =>
    cases rows with
    | nil => cases size
    | cons r rows =>
      rw [List.zip_cons_cons] at each
      rw [List.length_cons, List.take_succ_cons, List.map_cons, List.map_cons,
        each _ _ (List.mem_cons_self ..),
        ih (Nat.succ.inj size) fun p r inside => each p r (List.mem_cons_of_mem _ inside)]

/-- An operation that runs has transcript groups. -/
private theorem groups_exist {o : Op} {env : EvalEnv} {m last : Machine}
    (ran : runOp ctx env m o = some last) : ∃ groups, o.groups ctx env = some groups := by
  cases o with
  | base op =>
    obtain ⟨c, made, _⟩ := Option.bind_eq_some_iff.mp ran
    exact ⟨_, by rw [Op.groups, made]; rfl⟩
  | drop slot keys =>
    obtain ⟨values, each, ran⟩ := Option.bind_eq_some_iff.mp ran
    obtain ⟨final, at_, _⟩ := Option.bind_eq_some_iff.mp ran
    exact ⟨_, by rw [Op.groups, each]; simp only [Option.bind_eq_bind, Option.bind_some, at_]; rfl⟩

private theorem item_groups {item : Item} {groups : List (List Part)}
    {rows : List (Operand × List Operand)} {m last : Machine}
    (holds : ∀ step ∈ steps, Holds ctx hash w step)
    (found : item.op.parts steps Γ = some groups)
    (widths : item.op.widths = groups.map List.length)
    (size : (rows.take groups.length).length = groups.length)
    (each : ∀ parts r, (parts, r) ∈ groups.zip rows → fits steps Γ item parts r = Bool.true)
    (ran : runItem ctx (host w Γ) m item = some last) :
    item.groups ctx (host w Γ) = some ((rows.take groups.length).map (readRow w)) := by
  have live (ran : runOp ctx (host w Γ) m item.op = some last)
      (active : ∀ parts r, (parts, r) ∈ groups.zip rows → r.1.read w.native = one) :
      (item.op.groups ctx (host w Γ)).map (·.map (⟨none, ·⟩)) =
        some ((rows.take groups.length).map (readRow w)) := by
    obtain ⟨values, exists_⟩ := groups_exist ran
    rw [exists_, parts_read holds found exists_, Option.map_some, List.map_map,
      rows_read size fun p r inside =>
        row_active holds (each p r inside) (active p r inside)]
    rfl
  have gate (p r) (inside : (p, r) ∈ groups.zip rows) :
      activates steps Γ r.1 item.guard = Bool.true := by
    have := each p r inside
    simp only [fits, Bool.and_eq_true] at this
    exact this.1.1
  obtain ⟨guard, o⟩ := item
  cases guard with
  | none =>
    refine live ran fun p r inside => ?_
    rw [decide_eq_true_eq.mp (gate p r inside)]
    rfl
  | some t =>
    unfold runItem at ran
    unfold Item.groups
    dsimp only at *
    split at ran <;> try contradiction
    rename_i active value
    rw [value]
    cases active
    · rw [rows_read size fun p r inside => row_inactive (each p r inside)
        fun on => nomatch (activates_read holds (gate p r inside) value).mp on]
      simp [widths]
    · exact live ran fun p r inside => (activates_read holds (gate p r inside) value).mpr rfl

/-- When the check passes, a witness of the circuit publishes the groups of the plan's run. -/
theorem tied_groups {items : List Item} {rows : List (Operand × List Operand)}
    {m last : Machine} (holds : ∀ step ∈ steps, Holds ctx hash w step)
    (matched : tied steps Γ items rows = Bool.true)
    (ran : runItems ctx (host w Γ) items m = some last) :
    itemsGroups ctx (host w Γ) items = some (rows.map (readRow w)) := by
  induction items generalizing rows m with
  | nil => rw [List.isEmpty_iff.mp matched]; rfl
  | cons item items ih =>
    unfold tied at matched
    split at matched <;> try contradiction
    rename_i groups found
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at matched
    obtain ⟨⟨⟨widths, size⟩, each⟩, matched⟩ := matched
    unfold runItems at ran ih
    rw [List.foldlM_cons] at ran
    obtain ⟨next, first, ran⟩ := Option.bind_eq_some_iff.mp ran
    rw [itemsGroups, item_groups holds found widths size (fun p r inside => each _ inside) first,
      ih matched ran]
    simp only [Option.bind_eq_bind, Option.bind_some, ← List.map_append, List.take_append_drop]
    rfl

/-- Reducing the guarded keys does not change a group. -/
theorem groups_plain {env : EvalEnv} (items : List Item) :
    itemsGroups ctx env (items.map Item.plain) = itemsGroups ctx env items := by
  have one_ (item : Item) : item.plain.groups ctx env = item.groups ctx env := by
    obtain ⟨guard, o⟩ := item
    cases guard with
    | none => rfl
    | some g =>
      unfold Item.plain Item.groups
      dsimp only
      split
      · rename_i active
        congr 1
        cases o with
        | base op => simp only [Op.plain, Op.groups, instantiate_plain active]
        | drop slot keys => simp only [Op.plain, Op.groups, unselected_keys active]
      · congr 2
        cases o with
        | drop slot keys => simp [Op.plain, Op.widths]
        | base op =>
          cases op <;> try rfl
          · simp [Op.plain, plainOperation, Op.widths, ConfidentialTokenMintImpactGroups.widths]
          · rename_i alignment _
            cases alignment <;> rfl
          · rename_i keys
            cases keys <;>
              simp [Op.plain, plainOperation, Op.widths, ConfidentialTokenMintImpactGroups.widths]
      · rfl
  induction items with
  | nil => rfl
  | cons item items ih => rw [List.map_cons, itemsGroups, itemsGroups, one_, ih]

end OpenZeppelinPort.ConfidentialTokenNative
