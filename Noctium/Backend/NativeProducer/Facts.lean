import Noctium.Backend.NativeProducer.Fields

namespace Noctium.Backend.Native

open Lean

def maxInstructions : Nat := 8192

def maxInputs : Nat := Noctium.nativeInputLimit

def maxVectorLength : Nat := Noctium.nativeOperandLimit

def maxSymbolicNodes : Nat := 65536

def maxSymbolicEdges : Nat := 65536

def maxSymbolicDepth : Nat := 256

private def validIdentifier (name : String) : Bool :=
  name.startsWith "%" && name.length > 1 && name.utf8ByteSize ≤ 1024

inductive NativeValueType where
  | native | bool | byte | bytes32 | bytes (length : Nat) | jubjubScalar | jubjubPoint
  | foreign (kind : Foreign.Kind)
  deriving Repr, BEq, DecidableEq

def byteLength? : NativeValueType → Option Nat
  | .bytes32 => some 32
  | .bytes length => some length
  | _ => none

structure Fact where
  term : Term
  maximum : Nat
  valueType : NativeValueType := .native
  /-- Native typed decoding or a checked codec established this foreign value. -/
  foreignValid : Bool := false
  foreignNonidentity : Bool := false
  nodes : Nat := 1
  depth : Nat := 1
  assertedLessThan : Option (String × Nat) := none
  deriving Repr

structure State where
  definitions : List (String × Fact) := []
  inputCount : Nat := 0
  groupCount : Nat := 0
  assertionCount : Nat := 0
  establishedAssertions : List Term := []
  canonicalScalarInputs : List String := []
  requiredCoordinateEqualities : List (Term × Term) := []
  establishedCoordinateEqualities : List (Term × Term) := []

/-- Validation starts with no assertions. Only the newly asserted term
can repeat, so keep its first occurrence without comparing every prior pair. -/
def State.assertionsWith (state : State) (term : Term) : List Term :=
  term :: state.establishedAssertions.filter fun previous => previous != term

def combine (term : Term) (maximum : Nat) (children : List Fact) : Except String Fact := do
  let (nodes, edges) := Term.dagStats [term]
  let depth := 1 + (children.map (·.depth)).foldl max 0
  unless nodes ≤ maxSymbolicNodes && edges ≤ maxSymbolicEdges && depth ≤ maxSymbolicDepth do
    throw s!"native symbolic expression resource limit exceeded ({nodes} nodes, {edges} edges, depth {depth})"
  pure {term, maximum, nodes, depth}

def ensureGraphBudget (terms : List Term) : Except String Unit := do
  let (nodes, edges) := Term.dagStats terms
  ensure (nodes ≤ maxSymbolicNodes && edges ≤ maxSymbolicEdges)
    s!"native symbolic graph resource limit exceeded ({nodes} nodes, {edges} edges)"

/-- Returns the number of a literal, or zero for a value that can only be zero. -/
def knownNumber? (fact : Fact) : Option Nat :=
  if fact.maximum == 0 then some 0 else
    match fact.term with
    | .constant value => some value
    | _ => none

def operand (state : State) (text : String) : Except String Fact := do
  if text.startsWith "0x" then
    let value ← immediate text
    pure {term := .constant value, maximum := value}
  else
    ensure (validIdentifier text) "invalid native SSA reference"
    let some fact := state.definitions.lookup text | throw s!"native use before definition: {text}"
    pure fact

def requireNative (fact : Fact) : Except String Unit :=
  ensure (fact.valueType == .native) "native instruction operand must have Native type"

def requireForeignValid (fact : Fact) : Except String Unit :=
  match fact.valueType with
  | .foreign _ => ensure fact.foreignValid "foreign value lacks canonical typed validation"
  | _ => pure ()

def isForeignType : NativeValueType → Bool
  | .foreign _ => true
  | _ => false

def argument (state : State) (instruction : Json) (name : String) : Except String Fact := do
  operand state (← stringField instruction name)

def define (state : State) (name : String) (fact : Fact) : Except String State := do
  ensure (validIdentifier name) "invalid native SSA definition"
  ensure ((state.definitions.lookup name).isNone) s!"duplicate native SSA definition: {name}"
  let definitions := state.definitions ++ [(name, fact)]
  -- Check periodically so one large transcript cannot defer the aggregate
  -- graph limit until its final output. Each vector has its own 4096 cap.
  if definitions.length % 16 == 0 then
    ensureGraphBudget (definitions.map (·.2.term))
  pure {state with definitions}

def defineResult (state : State) (instruction : Json) (fact : Fact) : Except String State := do
  define state (← stringField instruction "output") fact

def defineByteChunks (state : State) (input : Fact) (length : Nat)
    (outputs : Array Json) : Except String State := do
  ensure (0 < length && length ≤ Noctium.maxByteSequenceOperationLength)
    "byte encoding length is unsupported"
  ensure (outputs.size == bytesChunkCount length) "byte encode chunk count mismatch"
  let mut state := state
  for index in List.range outputs.size do
    let name ← outputs[index]!.getStr?
    let fact ← combine (encodedBytesChunkTerm length input.term index)
      (2 ^ (8 * bytesChunkWidth length index) - 1) [input]
    state ← define state name fact
  pure state

def refine (state : State) (text : String) (maximum : Nat) : Except String State := do
  let fact ← operand state text
  requireNative fact
  if text.startsWith "%" then
    pure {state with definitions := state.definitions.map fun (name, value) =>
      (name, if name == text then {value with maximum := min value.maximum maximum} else value)}
  else
    ensure (fact.maximum ≤ maximum) "constant violates native range/equality constraint"
    pure state

def requireBoolean (fact : Fact) : Except String Unit :=
  ensure (fact.maximum ≤ 1) "native Boolean precondition is not established"

def arguments (state : State) (instruction : Json) (name : String) : Except String (List Fact) := do
  let values ← arrayField instruction name
  ensure (values.size ≤ maxVectorLength) "native operand vector resource limit exceeded"
  values.toList.mapM fun item => do operand state (← item.getStr?)

end Noctium.Backend.Native
