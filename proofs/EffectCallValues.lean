import proofs.ConfidentialTokenNativeInputs
import proofs.EffectCallMachine

/-! Ledger encodings of source values and the agreement of path operations.

A state declaration has a shape. `encodeTree` maps a source value of that shape to its
ledger node. Reading, replacing and removing a value along a path of keys then gives the
same result on both sides. The lemmas name no contract and no key type. -/
namespace Noctium.EffectCall

open Verification.NativeRelation
open OpenZeppelinPort.ConfidentialTokenMintCreditCompleteness (high low)
open OpenZeppelinPort.ConfidentialTokenMintNativeMeaning (ValidDigest)

/-- A private definition of the source evaluator. -/
elab "evaluator% " helper:ident : term => do
  let name := Lean.mkPrivateNameCore `Noctium.Semantics (`Noctium ++ helper.getId)
  return Lean.mkConst name

/-- Unfold one private definition of the source evaluator in the goal. -/
elab "unfold_evaluator " helper:ident : tactic => do
  let name := Lean.mkPrivateNameCore `Noctium.Semantics (`Noctium ++ helper.getId)
  Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent name)))

/-! ### Values -/

/-- The atom of an integer: the bytes that its largest value needs. -/
def wordTag (maximum : Nat) : Scalar := scalar (Nat.log2 maximum / 8 + 1)

/-- The ledger cell of one stored value or key. Other types have no encoding here. -/
def encodeValue : Ty → Value → Option Cell
  | .native, .native n => if n < Field.modulus then some ⟨[fieldTag], [scalar n]⟩ else none
  | .bool, .bool b => some ⟨[scalar 1], [bit b]⟩
  | .uint m, .uint found n =>
    if m = found ∧ m ≤ ScalarPolicy.maxUint ∧ n ≤ m then some ⟨[wordTag m], [scalar n]⟩
    else none
  | .bytes 32, .bytes 32 bs =>
    if bs.length = 32 ∧ ∀ b ∈ bs, b < 256 then
      some ⟨[scalar 32], [scalar (high bs), scalar (low bs)]⟩
    else none
  | _, _ => none

private theorem scalar_inj {a b : Nat} (one : a < Field.modulus) (two : b < Field.modulus)
    (same : scalar a = scalar b) : a = b := by
  have := congrArg Fin.val same
  rwa [scalar_no_wrap _ one, scalar_no_wrap _ two] at this

private theorem bit_inj {a b : _root_.Bool} (same : bit a = bit b) : a = b := by
  cases a <;> cases b <;> first | rfl | exact absurd same (by decide)

theorem digest_inj {a b : List Nat} (one : ValidDigest a) (two : ValidDigest b)
    (hi : scalar (high a) = scalar (high b)) (lo : scalar (low a) = scalar (low b)) :
    a = b := by
  rw [(OpenZeppelinPort.ConfidentialTokenMintSeedCompleteness.unpack one).2.2,
    (OpenZeppelinPort.ConfidentialTokenMintSeedCompleteness.unpack two).2.2]
  unfold high at hi
  unfold low at lo
  rw [hi, lo]

/-- Distinct values of one type have distinct cells. -/
theorem encodeValue_inj {ty : Ty} {a b : Value} {c : Cell} (one : encodeValue ty a = some c)
    (two : encodeValue ty b = some c) : a = b := by
  unfold encodeValue at one two
  split at one <;> try contradiction
  · split at two <;> try contradiction
    rw [Option.ite_none_right_eq_some] at one two
    have eq := one.2.trans two.2.symm
    simp only [Option.some.injEq, Cell.mk.injEq, List.cons.injEq, and_true, true_and] at eq
    rw [scalar_inj one.1 two.1 eq]
  · split at two <;> try contradiction
    have eq := one.trans two.symm
    simp only [Option.some.injEq, Cell.mk.injEq, List.cons.injEq, and_true, true_and] at eq
    rw [bit_inj eq]
  · split at two <;> try contradiction
    rw [Option.ite_none_right_eq_some] at one two
    obtain ⟨⟨rfl, fits, le⟩, one⟩ := one
    obtain ⟨⟨rfl, fits', le'⟩, two⟩ := two
    rename_i same
    cases same
    have eq := one.trans two.symm
    simp only [Option.some.injEq, Cell.mk.injEq, List.cons.injEq, and_true, true_and] at eq
    have fits := Nat.lt_of_le_of_lt fits ScalarPolicy.maxUint_lt_native
    rw [scalar_inj (Nat.lt_of_le_of_lt le fits) (Nat.lt_of_le_of_lt le'
      (Nat.lt_of_le_of_lt fits' ScalarPolicy.maxUint_lt_native)) eq]
  · split at two <;> try contradiction
    rw [Option.ite_none_right_eq_some] at one two
    have eq := one.2.trans two.2.symm
    simp only [Option.some.injEq, Cell.mk.injEq, List.cons.injEq, and_true, true_and] at eq
    rw [digest_inj one.1 two.1 eq.1 eq.2]

/-- Keys of one type compare alike before and after encoding. -/
theorem encodeValue_beq {ty : Ty} {a b : Value} {c d : Cell} (one : encodeValue ty a = some c)
    (two : encodeValue ty b = some d) : (a == b) = (c == d) := by
  have reflects : (a == b) = decide (a = b) := by
    unfold encodeValue at one two
    split at one <;> try contradiction
    all_goals split at two <;> try contradiction
    · rename_i x _ _ y _
      change (x == y) = _
      by_cases h : x = y <;> simp [h]
    · rename_i x _ _ y _
      change (x == y) = _
      cases x <;> cases y <;> rfl
    · rename_i a x _ _ _ b y _
      change (a == b && x == y) = _
      by_cases h : a = b <;> by_cases h' : x = y <;> simp [h, h']
    · rename_i x _ _ y _
      change (x == y) = _
      simp only [Value.bytes.injEq, true_and]
      by_cases h : x = y <;> simp [h]
  rw [reflects]
  by_cases h : a = b
  · subst h
    cases one.symm.trans two
    simp
  · rw [decide_eq_false h]
    refine (beq_false_of_ne ?_).symm
    rintro rfl
    exact h (encodeValue_inj one two)

/-! ### Records and keys -/

/-- The cell of consecutive fields. A record joins the atoms and the limbs of its fields. -/
def encodeFields : List Ty → List Value → Option Cell
  | [], [] => some ⟨[], []⟩
  | ty :: tys, v :: vs => (encodeValue ty v).bind fun c => (encodeFields tys vs).map fun d =>
      ⟨c.tags ++ d.tags, c.limbs ++ d.limbs⟩
  | _, _ => none

theorem encodeFields_cons {tys : List Ty} {v : Value} {vs : List Value} {c : Cell}
    (found : encodeFields tys (v :: vs) = some c) : ∃ ty rest one more, tys = ty :: rest ∧
      encodeValue ty v = some one ∧ encodeFields rest vs = some more ∧
        c = ⟨one.tags ++ more.tags, one.limbs ++ more.limbs⟩ := by
  cases tys with
  | nil => cases found
  | cons ty rest =>
    obtain ⟨one, here, found⟩ := Option.bind_eq_some_iff.mp found
    obtain ⟨more, others, rfl⟩ := Option.map_eq_some_iff.mp found
    exact ⟨ty, rest, one, more, rfl, here, others, rfl⟩

/-- Cells of one type have the same atoms and the same number of limbs. -/
private theorem encodeValue_layout {ty : Ty} {a b : Value} {c d : Cell}
    (one : encodeValue ty a = some c) (two : encodeValue ty b = some d) :
    c.tags = d.tags ∧ c.limbs.length = d.limbs.length := by
  unfold encodeValue at one two
  split at one <;> try contradiction
  all_goals split at two <;> try contradiction
  all_goals
    simp only [Option.ite_none_right_eq_some, Option.some.injEq] at one two
    first
    | (obtain ⟨_, rfl⟩ := one; obtain ⟨_, rfl⟩ := two; exact ⟨rfl, rfl⟩)
    | (rename_i same; cases same; obtain ⟨_, rfl⟩ := one; obtain ⟨_, rfl⟩ := two
       exact ⟨rfl, rfl⟩)
    | (obtain rfl := one; obtain rfl := two; exact ⟨rfl, rfl⟩)

/-- The limbs of a record determine its fields. -/
theorem encodeFields_inj {tys : List Ty} {xs ys : List Value} {c d : Cell}
    (one : encodeFields tys xs = some c) (two : encodeFields tys ys = some d)
    (same : c.limbs = d.limbs) : xs = ys := by
  induction xs generalizing tys ys c d with
  | nil =>
    cases tys <;> cases one
    cases ys <;> first | rfl | cases two
  | cons v vs ih =>
    obtain ⟨ty, tys, x, xs, rfl, here, others, rfl⟩ := encodeFields_cons one
    cases ys with
    | nil => cases two
    | cons u us =>
      obtain ⟨_, _, y, ys, eq, here', others', rfl⟩ := encodeFields_cons two
      cases eq
      obtain ⟨tags, size⟩ := encodeValue_layout here here'
      obtain ⟨left, right⟩ := List.append_inj same size
      obtain ⟨_, _⟩ := x
      obtain ⟨_, _⟩ := y
      cases tags
      cases left
      rw [ih others others' right, encodeValue_inj here here']

/-- The value of one record key field. The source keeps a field as its type and payload. -/
def fieldValue : Ty × List Nat → Option Value
  | (.native, [n]) => some (.native n)
  | (.bool, [0]) => some (.bool Bool.false)
  | (.bool, [1]) => some (.bool Bool.true)
  | (.uint m, [n]) => some (.uint m n)
  | (.bytes n, bs) => some (.bytes n bs)
  | _ => none

/-- A key type: a scalar or a flat record. -/
inductive Key where
  | scalar (ty : Ty)
  | record (tys : List Ty)
  deriving Repr, DecidableEq

def encodeKey : Key → Value → Option Cell
  | .scalar ty, v => encodeValue ty v
  | .record tys, .record fields => (fields.mapM fieldValue).bind (encodeFields tys)
  | .record .., _ => none

private theorem payload_beq (a b : List Nat) : List.beq a b = decide (a = b) := by
  change (a == b) = _
  by_cases same : a = b <;> simp [same]

private theorem fieldValue_beq {a b : Ty × List Nat} {v u : Value}
    (one : fieldValue a = some v) (two : fieldValue b = some u) :
    (a == b) = decide (v = u) := by
  unfold fieldValue at one two
  split at one <;> try contradiction
  all_goals split at two <;> try contradiction
  all_goals
    cases one
    cases two
    simp [BEq.beq, instBEqTy.beq, payload_beq]

private theorem fields_beq {a b : List (Ty × List Nat)} {vs us : List Value}
    (one : a.mapM fieldValue = some vs) (two : b.mapM fieldValue = some us) :
    (a == b) = decide (vs = us) := by
  induction a generalizing b vs us with
  | nil =>
    cases one
    cases b with
    | nil => cases two; rfl
    | cons y b =>
      rw [List.mapM_cons] at two
      obtain ⟨_, _, two⟩ := Option.bind_eq_some_iff.mp two
      obtain ⟨_, _, two⟩ := Option.bind_eq_some_iff.mp two
      cases two
      simp
  | cons x a ih =>
    rw [List.mapM_cons] at one
    obtain ⟨v, here, one⟩ := Option.bind_eq_some_iff.mp one
    obtain ⟨vs, others, one⟩ := Option.bind_eq_some_iff.mp one
    cases one
    cases b with
    | nil => cases two; simp
    | cons y b =>
      rw [List.mapM_cons] at two
      obtain ⟨u, here', two⟩ := Option.bind_eq_some_iff.mp two
      obtain ⟨us, others', two⟩ := Option.bind_eq_some_iff.mp two
      cases two
      rw [List.cons_beq_cons, fieldValue_beq here here', ih others others']
      simp

/-- Keys of one type compare alike before and after encoding. -/
theorem encodeKey_beq {key : Key} {a b : Value} {c d : Cell} (one : encodeKey key a = some c)
    (two : encodeKey key b = some d) : (a == b) = (c == d) := by
  cases key with
  | scalar => exact encodeValue_beq one two
  | record tys =>
    cases a <;> simp only [encodeKey, reduceCtorEq] at one
    cases b <;> simp only [encodeKey, reduceCtorEq] at two
    rename_i xs ys
    obtain ⟨vs, left, one⟩ := Option.bind_eq_some_iff.mp one
    obtain ⟨us, right, two⟩ := Option.bind_eq_some_iff.mp two
    refine (fields_beq left right).trans ?_
    by_cases same : vs = us
    · subst same
      cases one.symm.trans two
      simp
    · rw [decide_eq_false same]
      exact (beq_false_of_ne fun eq =>
        same (encodeFields_inj one two (congrArg Cell.limbs eq))).symm

/-! ### Association lists -/

/-- Encode the keys and the values of a map in order. -/
def encodeEntries {β ν : Type} (key : Value → Option Cell) (item : β → Option ν)
    (entries : List (Value × β)) : Option (List (Cell × ν)) :=
  entries.mapM fun e => (key e.1).bind fun k => (item e.2).map fun v => (k, v)

section Entries

variable {β ν : Type} {key : Value → Option Cell} {item : β → Option ν}
  {entries : List (Value × β)} {nodes : List (Cell × ν)}

theorem encodeEntries_cons {k : Value} {v : β} {out : List (Cell × ν)} :
    encodeEntries key item ((k, v) :: entries) = some out ↔
      ∃ c n rest, key k = some c ∧ item v = some n ∧
        encodeEntries key item entries = some rest ∧ out = (c, n) :: rest := by
  unfold encodeEntries
  rw [List.mapM_cons]
  cases key k <;> cases item v <;>
    cases List.mapM (fun e : Value × β => (key e.1).bind fun k => (item e.2).map (k, ·)) entries <;>
    simp [eq_comm]

theorem entries_length (found : encodeEntries key item entries = some nodes) :
    nodes.length = entries.length := by
  induction entries generalizing nodes with
  | nil => cases found; rfl
  | cons e entries ih =>
    obtain ⟨c, n, rest, _, _, tail, rfl⟩ := encodeEntries_cons.mp found
    simp [ih tail]

theorem entries_typed (found : encodeEntries key item entries = some nodes) :
    ∀ e ∈ entries, (∃ c, key e.1 = some c) ∧ ∃ n, item e.2 = some n := by
  induction entries generalizing nodes with
  | nil => simp
  | cons e entries ih =>
    obtain ⟨c, n, rest, one, two, tail, rfl⟩ := encodeEntries_cons.mp found
    exact List.forall_mem_cons.mpr ⟨⟨⟨c, one⟩, n, two⟩, ih tail⟩

theorem entries_lookup
    (alike : ∀ {a b c d}, key a = some c → key b = some d → (a == b) = (c == d))
    (found : encodeEntries key item entries = some nodes) {k : Value} {c : Cell}
    (at_ : key k = some c) : match entries.lookup k with
      | some v => ∃ n, nodes.lookup c = some n ∧ item v = some n
      | none => nodes.lookup c = none := by
  induction entries generalizing nodes with
  | nil => cases found; rfl
  | cons e entries ih =>
    obtain ⟨d, n, rest, one, two, tail, rfl⟩ := encodeEntries_cons.mp found
    rw [List.lookup_cons, List.lookup_cons, alike at_ one]
    cases c == d
    · exact ih tail
    · exact ⟨n, rfl, two⟩

theorem entries_filter (alike : ∀ {a b c d}, key a = some c → key b = some d → (a == b) = (c == d))
    (found : encodeEntries key item entries = some nodes) {k : Value} {c : Cell}
    (at_ : key k = some c) : encodeEntries key item (entries.filter fun e => !(e.1 == k)) =
      some (nodes.filter fun e => !(e.1 == c)) := by
  induction entries generalizing nodes with
  | nil => cases found; rfl
  | cons e entries ih =>
    obtain ⟨d, n, rest, one, two, tail, rfl⟩ := encodeEntries_cons.mp found
    rw [List.filter_cons, List.filter_cons, alike one at_]
    cases d == c
    · exact encodeEntries_cons.mpr ⟨d, n, _, one, two, ih tail, rfl⟩
    · exact ih tail

theorem entries_update (alike : ∀ {a b c d}, key a = some c → key b = some d → (a == b) = (c == d))
    (found : encodeEntries key item entries = some nodes) {k : Value} {c : Cell}
    (at_ : key k = some c) {v : β} {n : ν} (value : item v = some n) :
    encodeEntries key item (updateAssoc k v entries) = some (updateAssoc c n nodes) :=
  encodeEntries_cons.mpr ⟨c, n, _, at_, value, entries_filter alike found at_, rfl⟩

end Entries

/-! ### Shapes -/

inductive Shape where
  | null
  | scalar (ty : Ty)
  | counter
  | record (type : Types.CompositeType) (tys : List Ty)
  | list (tys : List Ty)
  | map (key : Key) (value : Shape)
  deriving Repr, DecidableEq

/-- The types of the stored fields of a record, in declaration order. The compiler lists the
same fields after it validates the declaration, and `tests/EffectCallInventory.lean` compares the
two on every state that it checks. -/
def fieldTypes (env : Types.CompositeEnv) : Nat → Types.CompositeType → Option (List Ty)
  | 0, _ => none
  | fuel + 1, type => match type with
    | .scalar ty => some [ty]
    | .bytes length => some [.bytes length]
    | .tuple items => (items.mapM (fieldTypes env fuel)).map List.flatten
    | .vector length item =>
      (fieldTypes env fuel item).map fun tys => (List.replicate length tys).flatten
    | .structure id => (env.structures.find? (·.id == id)).bind fun declaration =>
      (declaration.fields.mapM fun field => fieldTypes env fuel field.type).map List.flatten
    | _ => none

/-- The field types of a record. -/
def recordTypes (env : Types.CompositeEnv) (type : Types.CompositeType) : Option (List Ty) :=
  fieldTypes env 16 type

/-- Merkle trees have no shape. -/
def shapeOf : LedgerValueType → Option Shape
  | .scalar ty => some (.scalar ty)
  | .counter => some .counter
  | .map key value => (shapeOf value).map (.map (.scalar key))
  | .set key => some (.map (.scalar key) .null)
  | .recordSet env type =>
    (recordTypes env type).map fun tys => .map (.record tys) .null
  | .recordMapKey env type value =>
    (recordTypes env type).map fun tys => .map (.record tys) (.scalar value)
  | .recordMapComposite keyEnv key valueEnv value => (recordTypes keyEnv key).bind fun tys =>
    (recordTypes valueEnv value).map fun fields => .map (.record tys) (.record value fields)
  | .composite env type => (recordTypes env type).map (.record type)
  | .list env type => (recordTypes env type).map .list
  | .numberedSet .. | .merkleTree .. => none

/-- The shape below a path with these key types. -/
def Shape.at : Shape → List Key → Option Shape
  | s, [] => some s
  | .map key value, ty :: tys => if key = ty then value.at tys else none
  | _, _ => none

/-- A list node holds its head, its tail and its length. An empty list has no head. -/
def listNode (item : List Value → Option Node) : List (List Value) → Option Node
  | [] => some (.array [.null, .null, .cell (countCell 0)])
  | vs :: rest => (item vs).bind fun head => (listNode item rest).map fun tail =>
      .array [head, tail, .cell (countCell (rest.length + 1))]

/-- A pop leaves null in place of an empty list, on both sides. -/
def encodeTree : Shape → LedgerValue → Option Node
  | .null, .null => some .null
  | .scalar ty, .scalar v => (encodeValue ty v).map .cell
  | .counter, .scalar (.uint m n) =>
    if m = 2 ^ 64 - 1 ∧ n ≤ m then some (.cell (countCell n)) else none
  | .record type tys, .composite found vs =>
    if found = type then (encodeFields tys vs).map .cell else none
  | .list tys, .list entries =>
    if entries.length < 2 ^ 64 then listNode (fun vs => (encodeFields tys vs).map .cell) entries
    else none
  | .map key value, .map entries =>
    (encodeEntries (encodeKey key) (encodeTree value) entries).map .map
  | _, _ => none

/-- Encode the keys of a path with their declared types. -/
def encodeKeys : List Key → List Value → Option (List Cell)
  | [], [] => some []
  | ty :: tys, v :: vs => (encodeKey ty v).bind fun c => (encodeKeys tys vs).map (c :: ·)
  | _, _ => none

theorem encodeKeys_cons {tys : List Key} {v : Value} {vs : List Value} {cs : List Cell}
    (found : encodeKeys tys (v :: vs) = some cs) : ∃ ty rest c cs', tys = ty :: rest ∧
      cs = c :: cs' ∧ encodeKey ty v = some c ∧ encodeKeys rest vs = some cs' := by
  cases tys with
  | nil => cases found
  | cons ty rest =>
    obtain ⟨c, one, found⟩ := Option.bind_eq_some_iff.mp found
    obtain ⟨cs', two, rfl⟩ := Option.map_eq_some_iff.mp found
    exact ⟨ty, rest, c, cs', rfl, rfl, one, two⟩

theorem encodeTree_map {key : Key} {value : Shape} {root : LedgerValue} {node : Node}
    (found : encodeTree (.map key value) root = some node) : ∃ entries nodes,
      root = .map entries ∧ node = .map nodes ∧
        encodeEntries (encodeKey key) (encodeTree value) entries = some nodes := by
  cases root <;> simp only [encodeTree, reduceCtorEq, Option.map_eq_some_iff] at found
  obtain ⟨nodes, eq, rfl⟩ := found
  exact ⟨_, nodes, rfl, rfl, eq⟩

/-! ### Paths -/

/-- Follow a path of keys in a ledger node. -/
def nodeAt : Node → List Cell → Option Node
  | n, [] => some n
  | n, k :: ks => (child n k).bind (nodeAt · ks)

/-- Change the node at a path and store each changed container in its parent. -/
def nodeChange (f : Node → Option Node) : Node → List Cell → Option Node
  | n, [] => f n
  | n, k :: ks => (child n k).bind fun c => (nodeChange f c ks).bind (store n k ·)

/-- The source counterpart of `nodeChange`. -/
def treeChange (f : LedgerValue → Option LedgerValue) : LedgerValue → List Value →
    Option LedgerValue
  | v, [] => f v
  | .map entries, k :: ks => (entries.lookup k).bind fun c => (treeChange f c ks).map fun c' =>
      .map (updateAssoc k c' entries)
  | _, _ :: _ => none

theorem nodeAt_null {ks : List Cell} {n : Node} (found : nodeAt .null ks = some n) :
    n = .null := by
  cases ks with
  | nil => cases found; rfl
  | cons _ _ => cases found

theorem nodeChange_null {f : Node → Option Node} (empty : f .null = none) (ks : List Cell) :
    nodeChange f .null ks = none := by
  cases ks with
  | nil => exact empty
  | cons _ _ => rfl

theorem treeLookup_nil (root : LedgerValue) :
    (evaluator% treeLookup) root [] = some root := rfl

theorem treeLookup_cons (entries : List (Value × LedgerValue)) (k : Value) (ks : List Value) :
    (evaluator% treeLookup) (.map entries) (k :: ks) =
      (entries.lookup k).bind ((evaluator% treeLookup) · ks) := rfl

/-- A present source value has its encoding at the encoded path. Below a missing key the
ledger finds null or rejects. -/
theorem lookup_agrees {s inner : Shape} {tys : List Key} {root : LedgerValue} {node : Node}
    {ks : List Value} {cs : List Cell} (at_ : s.at tys = some inner)
    (stored : encodeTree s root = some node) (keys : encodeKeys tys ks = some cs) :
    match (evaluator% treeLookup) root ks with
    | some v => ∃ n, nodeAt node cs = some n ∧ encodeTree inner v = some n
    | none => ∀ n, nodeAt node cs = some n → n = .null := by
  induction ks generalizing s tys root node cs with
  | nil =>
    cases tys <;> cases keys
    cases Option.some.inj ((show s.at [] = some s by cases s <;> rfl).symm.trans at_)
    rw [treeLookup_nil]
    exact ⟨node, rfl, stored⟩
  | cons k ks ih =>
    obtain ⟨ty, tys, c, cs, rfl, rfl, one, two⟩ := encodeKeys_cons keys
    cases s <;> simp only [Shape.at, reduceCtorEq] at at_
    split at at_ <;> try contradiction
    rename_i same
    subst same
    obtain ⟨entries, nodes, rfl, rfl, eq⟩ := encodeTree_map stored
    have look := entries_lookup encodeKey_beq eq one
    rw [treeLookup_cons]
    revert look
    cases entries.lookup k with
    | none =>
      intro look
      simp only [nodeAt, child, look]
      exact fun n => nodeAt_null
    | some v =>
      rintro ⟨n, look, item⟩
      simp only [nodeAt, child, look]
      exact ih at_ item two

/-- Matching changes at the end of a path give matching roots, and fail together. -/
theorem change_agrees {F : LedgerValue → Option LedgerValue} {f : Node → Option Node}
    {s inner : Shape} {tys : List Key} {root : LedgerValue} {node : Node}
    {ks : List Value} {cs : List Cell} (at_ : s.at tys = some inner)
    (same : ∀ v n, encodeTree inner v = some n → match F v with
      | some v' => ∃ n', f n = some n' ∧ encodeTree inner v' = some n'
      | none => f n = none)
    (empty : f .null = none)
    (stored : encodeTree s root = some node) (keys : encodeKeys tys ks = some cs) :
    match treeChange F root ks with
    | some root' => ∃ node', nodeChange f node cs = some node' ∧
        encodeTree s root' = some node'
    | none => nodeChange f node cs = none := by
  induction ks generalizing s tys root node cs with
  | nil =>
    cases tys <;> cases keys
    cases Option.some.inj ((show s.at [] = some s by cases s <;> rfl).symm.trans at_)
    exact same root node stored
  | cons k ks ih =>
    obtain ⟨ty, tys, c, cs, rfl, rfl, one, two⟩ := encodeKeys_cons keys
    cases s <;> simp only [Shape.at, reduceCtorEq] at at_
    split at at_ <;> try contradiction
    rename_i agree
    subst agree
    obtain ⟨entries, nodes, rfl, rfl, eq⟩ := encodeTree_map stored
    have look := entries_lookup encodeKey_beq eq one
    revert look
    unfold treeChange
    cases entries.lookup k with
    | none => intro look; simp [nodeChange, child, look, nodeChange_null empty]
    | some v =>
      rintro ⟨n, look, item⟩
      have next := ih at_ item two
      revert next
      simp only [nodeChange, child, look, Option.bind_some, Option.getD_some]
      cases treeChange F v ks with
      | none => intro next; simp [next]
      | some v' =>
        rintro ⟨n', ran, enc⟩
        refine ⟨_, by rw [ran]; rfl, ?_⟩
        simp only [encodeTree, entries_update encodeKey_beq eq one enc, Option.map_some]

end Noctium.EffectCall
