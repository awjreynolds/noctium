import Noctium.Field

namespace Noctium.Verification.LedgerInstruction

inductive Alignment where
  | bytes (length : Nat)
  | compress
  | field
  deriving Repr, DecidableEq

structure Atom (α : Type) where
  alignment : Alignment
  words : List α
  deriving Repr, DecidableEq

abbrev Cell (α : Type) := List (Atom α)

inductive State (α : Type) where
  | null
  | cell (value : Cell α)
  | emptyMap
  | nullEntry (key : Cell α)
  | blankTree (height : Nat)
  | array (items : List (State α))
  deriving Repr

inductive Key (α : Type) where
  | stack
  | value (value : Cell α)
  deriving Repr

inductive Instruction (α : Type) where
  | lt
  | eq
  | type
  | size
  | new
  | and
  | or
  | neg
  | log
  | root
  | pop
  | popeq (cached : Bool) (result : Cell α)
  | addi (immediate : α)
  | subi (immediate : α)
  | push (storage : Bool) (value : State α)
  | branch (skip : Nat)
  | jmp (skip : Nat)
  | add
  | sub
  | concat (cached : Bool) (size : Nat)
  | member
  | rem (cached : Bool)
  | dup (depth : Nat)
  | swap (depth : Nat)
  | idx (cached pushPath : Bool) (path : List (Key α))
  | ins (cached : Bool) (levels : Nat)
  | checkpoint
  deriving Repr

abbrev Read (α : Type) := List Nat → Option (α × List Nat)

def word (bound : Nat) : Read Nat
  | value :: rest => if value < bound then some (value, rest) else none
  | [] => none

def many (read : Read α) : Nat → Read (List α)
  | 0, input => some ([], input)
  | count + 1, input => do
    let (first, input) ← read input
    let (rest, input) ← many read count input
    pure (first :: rest, input)

def each (read : α → Read β) : List α → Read (List β)
  | [], input => some ([], input)
  | item :: items, input => do
    let (first, input) ← read item input
    let (rest, input) ← each read items input
    pure (first :: rest, input)

def alignment : Read Alignment
  | tag :: rest =>
    if tag = Field.modulus - 2 then some (.field, rest)
    else if tag = Field.modulus - 1 then some (.compress, rest)
    else if tag < 2 ^ 32 then some (.bytes tag, rest)
    else none
  | [] => none

def Alignment.wordBounds : Alignment → List Nat
  | .field | .compress => [Field.modulus]
  | .bytes 0 => []
  | .bytes (length + 1) => 256 ^ (length % 31 + 1) :: List.replicate (length / 31) (256 ^ 31)

def Alignment.wordCount : Alignment → Nat
  | .field | .compress => 1
  | .bytes length => (length + 30) / 31

def atom (alignment : Alignment) : Read (Atom Nat) := fun input =>
  if input.length < alignment.wordCount then none
  else (each word alignment.wordBounds input).map fun (words, rest) => (⟨alignment, words⟩, rest)

def cell : Read (Cell Nat) := fun input => do
  let (count, input) ← word (2 ^ 32) input
  let (alignments, input) ← many alignment count input
  each atom alignments input

def key : Read (Key Nat) := fun input =>
  if input.head? = some (Field.modulus - 1) then some (.stack, input.tail)
  else (cell input).map fun (value, rest) => (.value value, rest)

def state : Nat → Read (State Nat)
  | 0, _ => none
  | nesting + 1, input => do
    let (tag, input) ← word (2 ^ 32) input
    match tag % 16, tag / 16 with
    | 0, 0 => pure (.null, input)
    | 1, 0 => (cell input).map fun (value, rest) => (.cell value, rest)
    | 2, 0 => pure (.emptyMap, input)
    | 2, 1 => do
      let (key, input) ← cell input
      let (_, input) ← word 1 input
      pure (.nullEntry key, input)
    | 3, length =>
      if length ≤ 16 then (many (state nesting) length input).map fun (items, rest) => (.array items, rest)
      else none
    | 4, height => if 2 ≤ height ∧ height ≤ 32 then pure (.blankTree height, input) else none
    | _, _ => none

def operands (opcode : Nat) (input : List Nat) : Option (Instruction Nat × List Nat) :=
  let immediate (build : Nat → Instruction Nat) :=
    (word (2 ^ 32) input).map fun (value, rest) => (build value, rest)
  let low := opcode % 16
  match opcode / 16, low with
  | 0, 1 => some (.lt, input)
  | 0, 2 => some (.eq, input)
  | 0, 3 => some (.type, input)
  | 0, 4 => some (.size, input)
  | 0, 5 => some (.new, input)
  | 0, 6 => some (.and, input)
  | 0, 7 => some (.or, input)
  | 0, 8 => some (.neg, input)
  | 0, 9 => some (.log, input)
  | 0, 10 => some (.root, input)
  | 0, 11 => some (.pop, input)
  | 0, 12 => (cell input).map fun (value, rest) => (.popeq false value, rest)
  | 0, 13 => (cell input).map fun (value, rest) => (.popeq true value, rest)
  | 0, 14 => immediate .addi
  | 0, 15 => immediate .subi
  | 1, 0 => (state input.length input).map fun (value, rest) => (.push false value, rest)
  | 1, 1 => (state input.length input).map fun (value, rest) => (.push true value, rest)
  | 1, 2 => immediate .branch
  | 1, 3 => immediate .jmp
  | 1, 4 => some (.add, input)
  | 1, 5 => some (.sub, input)
  | 1, 6 => immediate (.concat false)
  | 1, 7 => immediate (.concat true)
  | 1, 8 => some (.member, input)
  | 1, 9 => some (.rem false, input)
  | 1, 10 => some (.rem true, input)
  | 3, _ => some (.dup low, input)
  | 4, _ => some (.swap low, input)
  | 5, _ => (many key (low + 1) input).map fun (path, rest) => (.idx false false path, rest)
  | 6, _ => (many key (low + 1) input).map fun (path, rest) => (.idx true false path, rest)
  | 7, _ => (many key (low + 1) input).map fun (path, rest) => (.idx false true path, rest)
  | 8, _ => (many key (low + 1) input).map fun (path, rest) => (.idx true true path, rest)
  | 9, _ => some (.ins false low, input)
  | 10, _ => some (.ins true low, input)
  | 15, 15 => some (.checkpoint, input)
  | _, _ => none

def instruction : Read (Instruction Nat) := fun input => do
  let (opcode, input) ← word 256 input
  operands opcode input

def group (words : List Nat) : Option (Instruction Nat) :=
  match instruction words with
  | some (instruction, []) => some instruction
  | _ => none

end Noctium.Verification.LedgerInstruction
