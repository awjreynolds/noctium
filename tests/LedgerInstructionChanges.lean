import Lean
import Noctium.EntryPointHash
import Noctium.Semantics
import Noctium.Verification.LedgerInstructionMeaning

open Lean Noctium.Verification.LedgerInstruction

private abbrev Words := List Nat

private def modulus : Nat := Noctium.Field.modulus

private def replaced (words : Words) : List Words :=
  let fixed := [0, 1, 2, 3, 4, 5, 16, 17, 18, 19, 20, 32, 255, 256, 2 ^ 32 - 1, 2 ^ 32, 256 ^ 31 - 1,
    256 ^ 31, modulus - 3, modulus - 2, modulus - 1]
  words.zipIdx.flatMap fun (word, index) =>
    let near := [(word + 1) % modulus, (word + modulus - 1) % modulus, (word + 16) % modulus,
      (word + modulus - 16) % modulus]
    (near ++ fixed).map (words.set index ·)

private def removed (words : Words) : List Words :=
  (List.range words.length).map words.eraseIdx

private def inserted (words : Words) : List Words :=
  (List.range (words.length + 1)).flatMap fun index =>
    [0, 1, modulus - 2, modulus - 1].map (words.insertIdx index ·)

private def shortened (words : Words) : List Words :=
  (List.range words.length).map words.take

private def recoded (words : Words) : List Words :=
  (List.range 257).map (words.set 0 ·)

private def changes (words : Words) : List Words :=
  words :: replaced words ++ removed words ++ inserted words ++ shortened words ++ recoded words

private def Cell.projected (cell : Cell Nat) : Bool := cell.any (·.alignment == .compress)

private def State.projected : State Nat → Bool
  | .cell value | .nullEntry value => Cell.projected value
  | .array items => items.attach.any fun ⟨item, _⟩ => State.projected item
  | .null | .emptyMap | .blankTree _ => false

private def Instruction.projected : Instruction Nat → Bool
  | .popeq _ value => Cell.projected value
  | .push _ value => State.projected value
  | .idx _ _ path => path.any fun
    | .value value => Cell.projected value
    | .stack => false
  | _ => false

private def Cell.text (cell : Cell Nat) : String :=
  let tag (atom : Atom Nat) := match atom.alignment with
    | .bytes length => toString length
    | .field => "field"
    | .compress => "compress"
  s!"({",".intercalate (cell.map tag)}|{",".intercalate (cell.flatMap (·.words.map toString))})"

private def State.text : State Nat → String
  | .null => "null"
  | .cell value => s!"cell{Cell.text value}"
  | .emptyMap => "map"
  | .nullEntry value => s!"map{Cell.text value}"
  | .blankTree height => s!"tree {height}"
  | .array items => s!"[{",".intercalate (items.attach.map fun ⟨item, _⟩ => State.text item)}]"

private def Key.text : Key Nat → String
  | .stack => "stack"
  | .value value => Cell.text value

private def Instruction.text : Instruction Nat → String
  | .lt => "lt"
  | .eq => "eq"
  | .type => "type"
  | .size => "size"
  | .new => "new"
  | .and => "and"
  | .or => "or"
  | .neg => "neg"
  | .log => "log"
  | .root => "root"
  | .pop => "pop"
  | .popeq cached result => s!"popeq {cached} {Cell.text result}"
  | .addi immediate => s!"addi {immediate}"
  | .subi immediate => s!"subi {immediate}"
  | .push storage value => s!"push {storage} {State.text value}"
  | .branch skip => s!"branch {skip}"
  | .jmp skip => s!"jmp {skip}"
  | .add => "add"
  | .sub => "sub"
  | .concat cached size => s!"concat {cached} {size}"
  | .member => "member"
  | .rem cached => s!"rem {cached}"
  | .dup depth => s!"dup {depth}"
  | .swap depth => s!"swap {depth}"
  | .idx cached pushPath path =>
    s!"idx {cached} {pushPath} {",".intercalate (path.map Key.text)}"
  | .ins cached levels => s!"ins {cached} {levels}"
  | .checkpoint => "checkpoint"

private structure Verdicts where
  instruction : Option String
  complete : List Nat
  projected : List Nat
  deriving BEq, ToJson, FromJson

private def judged (words : Words) : Verdicts :=
  let read := (changes words).zipIdx.filterMap fun (changed, index) =>
    (group changed).map (index, Instruction.projected ·)
  let (projected, complete) := read.partition (·.2)
  ⟨(group words).map Instruction.text, complete.map (·.1), projected.map (·.1)⟩

private structure Constants where
  eventVersion : Nat
  events : List (Nat × Nat)
  effects : List Nat
  context : List Nat
  cells : List String
  digests : List String
  deriving ToJson, FromJson

namespace Table

open Noctium Noctium.Verification.LedgerInstructionMeaning

private def ctx : EvalContext := {
  modulus
  poseidon2 := fun _ _ _ => .error "poseidon2"
  persistentHash32 := fun bytes =>
    .ok ((EntryPointHash.sha256Bytes ⟨(bytes.map (·.toUInt8)).toArray⟩).map (·.toNat)) }

private def text (cell : Cell (Expr .native)) : Except String String := do
  let read ← cell.mapM fun atom => do
    pure (⟨atom.alignment, ← atom.words.mapM (·.eval ctx [])⟩ : Atom Nat)
  pure (Cell.text read)

private def kinds : List EventKind :=
  [.shieldedSpend, .shieldedReceive, .shieldedMint, .shieldedBurn, .unshieldedSpend,
    .unshieldedReceive, .unshieldedMint, .unshieldedBurn, .paused, .unpaused, .misc]

private def filled (byte : Nat) : Expr (.bytes 32) := .bytesLiteral 32 (List.replicate 32 byte)

private def actions : List ShieldedAction :=
  [.receive, .input, .output (.bool .true), .output (.bool .false),
    .output (.eq (.native 1) (.native 1)), .output (.eq (.native 1) (.native 2))]

private def read : Except String Constants := do
  let choices : List (Expr .bool) := [.bool .true, .bool .false]
  let tokens ← choices.mapM fun flag => text (token (filled 1) flag)
  let spends ← choices.mapM fun flag => text (spendKey (filled 1) (.bool .true) flag (filled 2))
  let digests ← actions.mapM fun action => do
    let digest ← (actionHash action (filled 3) (filled 4) (.uint (2 ^ 128 - 1) (2 ^ 127 + 5))
      (filled 5)).eval ctx []
    pure (",".intercalate (digest.map toString))
  pure {
    eventVersion := eventVersion
    events := kinds.map fun kind => (eventTag kind, eventSize kind)
    effects := [claimSlot .nullifier, claimSlot .receive, claimSlot .spend, contractCalls, shieldedMints,
      unshieldedMints, unshieldedInputs, unshieldedOutputs, unshieldedSpends]
    context := [ownAddress, blockTime, balances, callerAddress]
    cells := tokens ++ spends ++ [← text (contractCaller (filled 2))]
    digests }

end Table

private structure Fixture where
  meaning : Option Constants := none
  ledger : List (List String)
  refused : List (List String)
  verdicts : List Verdicts
  deriving ToJson, FromJson

private def numbers (groups : List (List String)) : Except String (List Words) :=
  groups.mapM fun words => words.mapM fun word =>
    match word.toNat? with
    | some number => pure number
    | none => throw s!"not a decimal word: {word}"

private def Fixture.withVerdicts (fixture : Fixture) (encoder : List (List String)) :
    Except String Fixture := do
  let groups := (encoder ++ fixture.ledger ++ fixture.refused).eraseDups
  pure {fixture with meaning := some (← Table.read), verdicts := (← numbers groups).map judged}

private def parsed [FromJson α] (text : String) : Except String α := do
  fromJson? (← Json.parse text)

def main : List String → IO Unit
  | [encoder, changes] => do
    let encoder ← IO.ofExcept (parsed (← IO.FS.readFile encoder))
    let fixture : Fixture ← IO.ofExcept (parsed (← IO.FS.readFile changes))
    IO.println (toJson (← IO.ofExcept (fixture.withVerdicts encoder))).compress
  | _ => throw (.userError "expected the encoder groups and the changes fixture")
