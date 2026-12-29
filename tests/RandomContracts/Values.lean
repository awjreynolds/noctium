import tests.RandomContracts.Edges
import Noctium.IR
import Noctium.Semantics
import Lean.Data.Json

namespace RandomContracts
open Lean (Json toJson)
open Noctium (Ty Value LedgerValue LedgerValueType StateDecl LedgerState EvalEnv)

instance : Inhabited Value := ⟨.native 0⟩
instance : Inhabited LedgerValue := ⟨.null⟩

structure Hints where
  numbers : List Nat := []
  words : List String := ["", "a", "zz", "~~~~", "Noctium"]

def Hints.ofText (text : String) : Hints :=
  let numbers := (text.splitToList fun letter => !letter.isDigit).filterMap String.toNat?
  {numbers := (numbers.flatMap fun value => [value, value + 1, value - 1]).eraseDups}

private def number (hints : Hints) (maximum : Nat) (ends : List Nat) : Gen Nat := do
  match ← below 6 with
  | 0 => below (maximum + 1)
  | 1 | 2 =>
    let near := hints.numbers.filter (· ≤ maximum)
    if near.isEmpty then pick ends else pick near
  | 3 => return min maximum (← below 4)
  | _ => pick ends

private def byteValues (hints : Hints) (length : Nat) : Gen (List Nat) := do
  match ← below 6 with
  | 0 => return List.replicate length 0
  | 1 => return List.replicate length 255
  | 2 => return (List.range length).map fun index => if index == 0 then 1 else 0
  | 3 => several length (below 256)
  | 4 => do
    let value ← pick (hints.numbers ++ [1])
    return (List.range length).map fun index => value / 256 ^ index % 256
  | _ => do
    let text := (← pick hints.words).toUTF8.toList.map UInt8.toNat
    return (text ++ List.replicate length 0).take length

def value (hints : Hints) : Ty → Gen Value
  | .native => return .native (← number hints (Noctium.Field.modulus - 1) fieldEdges)
  | .bool => return .bool ((← below 2) == 1)
  | .uint maximum => return .uint maximum (← number hints maximum (edges maximum))
  | .bytes length => return .bytes length (← byteValues hints length)
  | type => panic! s!"no random value of {repr type}"

private def distinct (hints : Hints) (key : Ty) : Gen (List Value) :=
  return (← several (← below 4) (value hints key)).eraseDups

private def leaves (environment : Noctium.Types.CompositeEnv) (type : Noctium.Types.CompositeType) :
    List Ty :=
  match LedgerValueType.listElementFields environment type with
  | .ok fields => fields.map (·.2)
  | .error _ => []

private def recordLeaves (environment : Noctium.Types.CompositeEnv)
    (type : Noctium.Types.CompositeType) : List Ty :=
  match LedgerValueType.mapRecordFields environment type with
  | .ok fields => fields.map (·.2)
  | .error _ => []

def counterMaximum : Nat := 2 ^ 64 - 1

partial def stored (hints : Hints) : LedgerValueType → Gen LedgerValue
  | .scalar type => return .scalar (← value hints type)
  | .map key child => do
    let keys ← distinct hints key
    return .map (← keys.mapM fun key => return (key, ← stored hints child))
  | .set key => return .map ((← distinct hints key).map (·, .null))
  | .counter => do
    let count ← number hints counterMaximum (edges counterMaximum)
    return .scalar (.uint counterMaximum count)
  | .list environment type => do
    let types := leaves environment type
    return .list (← several (← below 4) (types.mapM (value hints)))
  | .composite environment type =>
    return .composite type (← (recordLeaves environment type).mapM (value hints))
  | type => panic! s!"no random state of {repr type}"

def startingState (hints : Hints) (fields : List StateDecl) : Gen LedgerState := do
  let mut state : LedgerState := {}
  for field in fields do
    match field.kind with
    | .cell type => state := {state with cells := state.cells ++ [(field.name, ← value hints type)]}
    | .map key type => do
      let entries ← (← distinct hints key).mapM fun key => return (key, ← value hints type)
      state := {state with maps := state.maps ++ [(field.name, entries)]}
    | .tree schema =>
      state := {state with trees := state.trees ++ [(field.name, ← stored hints schema)]}
    | kind => panic! s!"no random state of {repr kind}"
  return state

def valueJson : Value → Json
  | .native number | .uint _ number => toJson (toString number)
  | .bool flag => toJson flag
  | .bytes _ values => Json.mkObj [("kind", .str "bytes"), ("values", toJson values)]
  | _ => .null

def readValue (type : Ty) (source : Json) : Except String Value := do
  let digits := do
    let text ← source.getStr?
    let some number := text.toNat? | throw s!"no number: {text}"
    pure number
  match type with
  | .native => return .native (← digits)
  | .uint maximum => return .uint maximum (← digits)
  | .bool => return .bool (← source.getBool?)
  | .bytes length => return .bytes length (← source.getObjValAs? (List Nat) "values")
  | _ => throw "unsupported value"

partial def readStored : LedgerValueType → Json → Except String LedgerValue
  | .scalar type, source => return .scalar (← readValue type source)
  | .counter, source => return .scalar (← readValue (.uint counterMaximum) source)
  | .map key child, source => do
    let rows ← (← source.getArr?).toList.mapM fun row => do
      return (← readValue key (← row.getArrVal? 0), ← readStored child (← row.getArrVal? 1))
    return .map rows
  | .set key, source => do
    return .map (← (← source.getArr?).toList.mapM fun row => return (← readValue key
        (← row.getArrVal? 0), .null))
  | .list environment type, source => do
    let types := leaves environment type
    return .list (← (← source.getArr?).toList.mapM fun row => do
      (types.zip (← row.getArr?).toList).mapM fun (type, item) => readValue type item)
  | .composite environment type, source => do
    let types := recordLeaves environment type
    return .composite type (← (types.zip (← source.getArr?).toList).mapM fun (type, item) =>
        readValue type item)
  | _, _ => throw "unsupported state"

def readInputs (inputs : List Noctium.Input) (source : Json) : Except String EvalEnv :=
  inputs.mapM fun input => return (input.name, ← readValue input.ty
      (← source.getObjVal? input.name))

def readState (fields : List StateDecl) (source : Json) : Except String LedgerState := do
  let mut state : LedgerState := {}
  for field in fields do
    let held ← source.getObjVal? field.name
    match field.kind with
    | .cell type => state := {state with cells := state.cells ++ [(field.name,
          ← readValue type held)]}
    | .map key type =>
      let .map entries ← readStored (.map key (.scalar type)) held | throw "unsupported map"
      let entries := entries.filterMap fun (key, item) => match item with
        | .scalar item => some (key, item)
        | _ => none
      state := {state with maps := state.maps ++ [(field.name, entries)]}
    | .tree schema => state := {state with trees := state.trees ++ [(field.name,
          ← readStored schema held)]}
    | _ => throw "unsupported field"
  return state

end RandomContracts
