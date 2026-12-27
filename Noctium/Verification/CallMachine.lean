import Noctium.Verification.RelationExecution

/-! The ledger operations which a straight-line caller publishes: cell reads,
cell writes and contract-call claims. The transitions follow `onchain-vm` at
midnight-ledger commit `a2b3012`. A call starts with its contract state on top
of a stack that also holds the effects of the call and the call context. -/

namespace Noctium.Verification.CallMachine

open NativeRelation RelationExecution

/-- An aligned value. `atoms` holds one alignment word for each value. -/
structure Cell (α : Type) where
  atoms : List Scalar
  values : List α
  deriving Repr, DecidableEq

/-- Alignment word of a field element, which the ledger writes as minus two. -/
def fieldAtom : Scalar := scalar (Field.modulus - 2)

def bytesAtom (length : Nat) : Scalar := scalar length

/-- Alignment word of a value published by its hash, which the ledger writes as minus one. -/
def hashAtom : Scalar := scalar (Field.modulus - 1)

/-- Field elements which the ledger publishes for one aligned value: 31 bytes in each. -/
def atomWords (atom : Scalar) : Nat :=
  if atom = fieldAtom ∨ atom = hashAtom then 1 else (atom.val + 30) / 31

/-- Bytes which the alignment of one value allows. `step` bounds `concat` by their
sum. The VM bounds it by the serialized size of both cells instead, which counts
values without trailing zeros and adds length and alignment bytes. The two bounds
can disagree in general. They agree for `claimOps`, the only use of `concat` here:
a call number and `CallEffects.claimAtoms` are 8 + 96 bytes wide and serialize to at
most 10 + 109 bytes, so both sums stay below the bound of 160 for every claim. -/
def atomWidth (atom : Scalar) : Nat := if atom = fieldAtom then 32 else atom.val

inductive Op (α : Type) where
  | duplicate
  | swap
  | size
  | pushNull
  | push (value : Cell α)
  | pushStored (value : Cell α)
  | popEqual (value : Cell α)
  | index (key : Cell α)
  /-- Index a cached container and leave the path below the child. -/
  | enter (key : Cell α)
  /-- Join the two top cells, the lower one first. -/
  | concat (bound : Nat)
  | insertStored
  /-- Insert through two containers whose path is on the stack. -/
  | insertTwice
  deriving Repr, DecidableEq

variable {α β : Type}

def Cell.map (change : α → β) (cell : Cell α) : Cell β :=
  ⟨cell.atoms, cell.values.map change⟩

/-- The field elements which a cell contributes to a public group. -/
def Cell.fields (constant : Scalar → α) (cell : Cell α) : List α :=
  constant (scalar cell.atoms.length) :: cell.atoms.map constant ++ cell.values

/-- The public group of one operation. Every group starts with the opcode. -/
def Op.fields (constant : Scalar → α) : Op α → List α
  | .duplicate => [constant (scalar 0x30)]
  | .swap => [constant (scalar 0x40)]
  | .size => [constant (scalar 0x04)]
  | .pushNull => [constant (scalar 0x10), constant (scalar 0)]
  | .push value => constant (scalar 0x10) :: constant (scalar 1) :: value.fields constant
  | .pushStored value => constant (scalar 0x11) :: constant (scalar 1) :: value.fields constant
  | .popEqual value => constant (scalar 0x0c) :: value.fields constant
  | .index key => constant (scalar 0x50) :: key.fields constant
  | .enter key => constant (scalar 0x80) :: key.fields constant
  | .concat bound => [constant (scalar 0x17), constant (scalar bound)]
  | .insertStored => [constant (scalar 0x91)]
  | .insertTwice => [constant (scalar 0xa2)]

def Op.map (change : α → β) : Op α → Op β
  | .duplicate => .duplicate
  | .swap => .swap
  | .size => .size
  | .pushNull => .pushNull
  | .push value => .push (value.map change)
  | .pushStored value => .pushStored (value.map change)
  | .popEqual value => .popEqual (value.map change)
  | .index key => .index (key.map change)
  | .enter key => .enter (key.map change)
  | .concat bound => .concat bound
  | .insertStored => .insertStored
  | .insertTwice => .insertTwice

/-- The public group of an operation in an actual transcript. -/
abbrev group (op : Op Scalar) : List Scalar := op.fields id

theorem Cell.fields_map (constant : Scalar → α) (constant' : Scalar → β) (change : α → β)
    (keeps : ∀ value, change (constant value) = constant' value) (cell : Cell α) :
    (cell.fields constant).map change = (cell.map change).fields constant' := by
  simp [Cell.fields, Cell.map, keeps, Function.comp_def]

theorem Op.fields_map (constant : Scalar → α) (constant' : Scalar → β) (change : α → β)
    (keeps : ∀ value, change (constant value) = constant' value) (op : Op α) :
    (op.fields constant).map change = (op.map change).fields constant' := by
  cases op <;>
    simp [Op.fields, Op.map, keeps, Cell.fields_map constant constant' change keeps]

/-- A cell which the ledger can publish: its alignment says how many field elements
the values take. Alignments with alternatives are outside this model. -/
def Cell.fits (cell : Cell α) : _root_.Bool :=
  decide (cell.atoms.length < Field.modulus ∧
    cell.values.length = (cell.atoms.map atomWords).sum)

/-- Alignment counts and the bound of `concat` are published modulo the field,
so the fields determine an operation only when they fit. -/
def Op.fits : Op α → _root_.Bool
  | .push cell | .pushStored cell | .popEqual cell | .index cell | .enter cell => cell.fits
  | .concat bound => decide (bound < Field.modulus)
  | _ => true

theorem Op.fits_map (change : α → β) (op : Op α) : (op.map change).fits = op.fits := by
  cases op <;> simp [Op.fits, Op.map, Cell.fits, Cell.map]

theorem scalar_inj {left right : Nat} (leftFits : left < Field.modulus)
    (rightFits : right < Field.modulus) (same : scalar left = scalar right) : left = right := by
  have := congrArg Fin.val same
  simpa [scalar, Nat.mod_eq_of_lt leftFits, Nat.mod_eq_of_lt rightFits] using this

/-- The fields of a cell say where they end. -/
private theorem Cell.fields_prefix {left right : Cell Scalar} (leftFits : left.fits = true)
    (rightFits : right.fits = true) {leftRest rightRest : List Scalar}
    (same : left.fields id ++ leftRest = right.fields id ++ rightRest) :
    left = right ∧ leftRest = rightRest := by
  obtain ⟨leftAtoms, leftValues⟩ := left
  obtain ⟨rightAtoms, rightValues⟩ := right
  obtain ⟨leftSmall, leftLength⟩ := of_decide_eq_true leftFits
  obtain ⟨rightSmall, rightLength⟩ := of_decide_eq_true rightFits
  simp only [Cell.fields, id_eq, List.map_id, List.cons_append, List.append_assoc,
    List.cons.injEq] at same leftSmall rightSmall leftLength rightLength
  obtain ⟨rfl, tail⟩ := List.append_inj same.2 (scalar_inj leftSmall rightSmall same.1)
  obtain ⟨rfl, rest⟩ := List.append_inj tail (leftLength.trans rightLength.symm)
  exact ⟨rfl, rest⟩

/-- The fields of an operation say where they end. -/
private theorem group_prefix {left right : Op Scalar} (leftFits : left.fits = true)
    (rightFits : right.fits = true) {leftRest rightRest : List Scalar}
    (same : group left ++ leftRest = group right ++ rightRest) :
    left = right ∧ leftRest = rightRest := by
  cases left <;> cases right <;>
    simp only [group, Op.fields, id_eq, List.cons_append, List.nil_append, List.cons.injEq,
      true_and] at same <;>
    first
    | exact ⟨rfl, same⟩
    | (obtain ⟨rfl, rest⟩ := Cell.fields_prefix leftFits rightFits same
       exact ⟨rfl, rest⟩)
    | (rw [scalar_inj (of_decide_eq_true leftFits) (of_decide_eq_true rightFits) same.1]
       exact ⟨rfl, same.2⟩)
    | (exfalso
       have opcode := same.1
       revert opcode
       decide)

/-- The flat public vector fixes the operations. No group boundary is needed. -/
theorem flat_inj {left right : List (Op Scalar)} (leftFit : ∀ op ∈ left, op.fits = true)
    (rightFit : ∀ op ∈ right, op.fits = true)
    (same : (left.map group).flatten = (right.map group).flatten) : left = right := by
  have some_field (op : Op Scalar) (rest : List Scalar) : group op ++ rest ≠ [] := by
    cases op <;> simp [group, Op.fields]
  induction left generalizing right with
  | nil =>
    cases right with
    | nil => rfl
    | cons other others => exact (some_field _ _ same.symm).elim
  | cons op rest ih =>
    cases right with
    | nil => exact (some_field _ _ same).elim
    | cons other others =>
      obtain ⟨rfl, tail⟩ := group_prefix (leftFit op (by simp)) (rightFit other (by simp)) same
      rw [ih (fun op inside => leftFit op (by simp [inside]))
        (fun op inside => rightFit op (by simp [inside])) tail]

/-- What the stack of a straight-line caller can hold. The effects record only
its claimed contract calls, because no covered operation changes the others. -/
inductive Node where
  | null
  | cell (value : Cell Scalar)
  | state (slots : List (Cell Scalar))
  | claims (entries : List (Cell Scalar))
  | effects (claims : List (Cell Scalar))
  | context
  deriving Repr, DecidableEq

/-- The key of a root slot. -/
def slotKey (index : Nat) : Cell Scalar := ⟨[bytesAtom 1], [scalar index]⟩

/-- Position of the claimed contract calls among the effects. -/
def claimsKey : Cell Scalar := ⟨[bytesAtom 1], [scalar 3]⟩

def slotOf : Cell Scalar → Option Nat
  | ⟨[atom], [value]⟩ => if atom = bytesAtom 1 then some value.val else none
  | _ => none

/-- Claimed calls are a set, which the ledger stores as a map to null. -/
def addClaim (claims : List (Cell Scalar)) (claim : Cell Scalar) : List (Cell Scalar) :=
  if claim ∈ claims then claims else claims ++ [claim]

/-- One ledger operation. An operation which does not apply fails the call. -/
def step : Op Scalar → List Node → Option (List Node)
  | .duplicate, top :: rest => some (top :: top :: rest)
  | .swap, top :: next :: rest => some (next :: top :: rest)
  | .size, .claims entries :: rest =>
    some (.cell ⟨[bytesAtom 8], [scalar entries.length]⟩ :: rest)
  | .pushNull, rest => some (.null :: rest)
  | .push value, rest => some (.cell value :: rest)
  | .pushStored value, rest => some (.cell value :: rest)
  | .popEqual value, .cell found :: rest => if found = value then some rest else none
  | .index key, .state slots :: rest => do
    let found ← slots[← slotOf key]?
    some (.cell found :: rest)
  | .enter key, .effects claims :: rest =>
    if key = claimsKey then some (.claims claims :: .cell key :: .effects claims :: rest) else none
  | .concat bound, .cell last :: .cell first :: rest =>
    if ((first.atoms ++ last.atoms).map atomWidth).sum ≤ bound then
      some (.cell ⟨first.atoms ++ last.atoms, first.values ++ last.values⟩ :: rest)
    else none
  | .insertStored, .cell value :: .cell key :: .state slots :: rest => do
    let index ← slotOf key
    if index < slots.length then some (.state (slots.set index value) :: rest) else none
  | .insertTwice, .null :: .cell claim :: .claims entries :: .cell key :: .effects _ :: rest =>
    if key = claimsKey then some (.effects (addClaim entries claim) :: rest) else none
  | _, _ => none

def run : List (Op Scalar) → List Node → Option (List Node)
  | [], stack => some stack
  | op :: rest, stack => (step op stack).bind (run rest)

theorem run_append (first second : List (Op Scalar)) (stack : List Node) :
    run (first ++ second) stack = (run first stack).bind (run second) := by
  induction first generalizing stack with
  | nil => rfl
  | cons op rest ih => cases moved : step op stack <;> simp [run, moved, ih]

/-- The stack between two source effects. -/
def stack (slots claims : List (Cell Scalar)) : List Node :=
  [.state slots, .effects claims, .context]

def readOps (constant : Scalar → α) (index : Nat) (value : Cell α) : List (Op α) :=
  [.duplicate, .index ((slotKey index).map constant), .popEqual value]

def writeOps (constant : Scalar → α) (index : Nat) (value : Cell α) : List (Op α) :=
  [.push ((slotKey index).map constant), .pushStored value, .insertStored]

/-- `concat` admits the sequence number, two 32-byte values and a field. -/
def claimOps (constant : Scalar → α) (value : Cell α) : List (Op α) :=
  [.swap, .enter (claimsKey.map constant), .duplicate, .size, .push value, .concat 160, .pushNull,
    .insertTwice, .swap]

/-- The ledger's own key for a claim: its number in the call, then the callee
address, the entrypoint hash and the communication commitment. -/
def numbered (position : Nat) (claim : Cell Scalar) : Cell Scalar :=
  ⟨bytesAtom 8 :: claim.atoms, scalar position :: claim.values⟩

theorem run_read {index : Nat} (fits : index < Field.modulus) (value : Cell Scalar)
    (slots claims : List (Cell Scalar)) :
    run (readOps id index value) (stack slots claims) =
      if slots[index]? = some value then some (stack slots claims) else none := by
  cases found : slots[index]? with
  | none => simp [run, readOps, step, stack, slotKey, Cell.map, slotOf, scalar,
      Nat.mod_eq_of_lt fits, found]
  | some cell => simp [run, readOps, step, stack, slotKey, Cell.map, slotOf, scalar,
      Nat.mod_eq_of_lt fits, found]

theorem run_write {index : Nat} (fits : index < Field.modulus) (value : Cell Scalar)
    (slots claims : List (Cell Scalar)) :
    run (writeOps id index value) (stack slots claims) =
      if index < slots.length then some (stack (slots.set index value) claims) else none := by
  by_cases inside : index < slots.length <;>
    simp [run, writeOps, step, stack, slotKey, Cell.map, slotOf, scalar,
      Nat.mod_eq_of_lt fits, inside]

theorem run_claim (value : Cell Scalar) (slots claims : List (Cell Scalar))
    (narrow : (value.atoms.map atomWidth).sum ≤ 152) :
    run (claimOps id value) (stack slots claims) =
      some (stack slots (addClaim claims (numbered claims.length value))) := by
  have eight : atomWidth (bytesAtom 8) = 8 := by decide
  have width : 8 + (value.atoms.map atomWidth).sum ≤ 160 := by omega
  simp [run, claimOps, step, stack, Cell.map, numbered, claimsKey, eight, width]

end Noctium.Verification.CallMachine
