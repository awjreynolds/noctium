import Noctium.Verification.ReuseEvaluator

/-! Generated programs for comparing `nativeRows` with the pinned ZKIR 4
executor. `main` prints one case for each line. The other half of the test is
`runtime/tests/reuse_evaluator.rs`. Agreement on these programs is test
evidence. It is not a proof that the two evaluators are equal. -/
namespace ReuseEvaluatorTests

open Lean Noctium.Backend Noctium.Verification
open Noctium (Value bytesChunkCount)
open ReuseSemantics ReuseEvaluator
open ReuseLeaves (chunkValues)
open Zkir (instruction fieldImmediate)

private abbrev modulus : Nat := Noctium.Field.modulus
private abbrev scalarOrder : Nat := Noctium.Jubjub.scalarOrder

private def nativeType : String := "Scalar<BLS12-381>"
private def scalarType : String := "Scalar<Jubjub>"
private def bytesType (length : Nat) : String := s!"Bytes<{length}>"

private def natives (values : List Value) : List Nat := values.filterMap fun
  | .native value => some value
  | _ => none

/-- A program under construction. It runs as it grows, so later rows can be
chosen near the values that earlier rows produced. -/
private structure Draft where
  seed : Nat
  next : Nat := 0
  rows : Array Json := #[]
  machine : Machine := {}
  pool : Array (String × String) := #[]
  packed : Array (Nat × List String) := #[]
  shown : Array Nat := #[]
  publicStream : List Nat := []
  privateStream : List Nat := []
  stopped : _root_.Bool := false

private abbrev Draw := StateM Draft

/-- A pseudorandom number below `bound`. -/
private def below (bound : Nat) : Draw Nat := modifyGet fun draft =>
  let seed := (draft.seed * 6364136223846793005 + 1442695040888963407) % 2 ^ 64
  (seed / 2 ^ 20 % max bound 1, {draft with seed})

private def oneIn (count : Nat) : Draw _root_.Bool := return (← below count) == 0

private def choose [Inhabited α] (items : Array α) : Draw α := return items[← below items.size]!

private def wide : Draw Nat := do
  let mut value := 0
  for _ in List.range 6 do value := value * 2 ^ 44 + (← below (2 ^ 44))
  return value

/-- A field element, often at a boundary. -/
private def number : Draw Nat := do
  match ← below 6 with
  | 0 => below 4
  | 1 => below 256
  | 2 => return (2 ^ (← below 255) + (← below 3) - 1) % modulus
  | 3 => return modulus - 1 - (← below 3)
  | 4 => return scalarOrder + (← below 3) - 1
  | _ => return (← wide) % modulus

private def fresh (type : String) : Draw String := modifyGet fun draft =>
  let name := s!"%v{draft.next}"
  (name, {draft with next := draft.next + 1, pool := draft.pool.push (name, type)})

/-- Add a row and run it. Nothing follows a row that failed. -/
private def push (op : String) (fields : List (String × Json)) : Draw Unit := modify fun draft =>
  if draft.stopped then draft else
    let raw := instruction op fields
    let draft := {draft with rows := draft.rows.push raw}
    match draft.machine.step raw with
    | none => {draft with stopped := true}
    | some machine =>
      let values := operands machine.values raw
      let shown := match op, values.guard, values.inputs with
        | "impact", some [.native 1], some shown => natives shown
        | _, _, _ => []
      {draft with machine, shown := draft.shown ++ shown.toArray}

private def valueOf (text : String) : Draw (Option Value) :=
  return readText (← get).machine.values text

private def lengthOf (name : String) : Draw Nat := do
  match ← valueOf name with
  | some (.bytes length _) => return length
  | _ => return 1

/-- Bind the encoding of a value to public transcript entries. -/
private def expose (name type : String) : Draw Unit := do
  let mut shown := [name]
  if type.startsWith "Bytes<" then
    let length ← lengthOf name
    shown ← (List.range (bytesChunkCount length)).mapM fun _ => fresh nativeType
    push "bytes_into_natives" [("bytes", toJson name), ("outputs", toJson shown)]
    modify fun draft => {draft with packed := draft.packed.push (length, shown)}
  else if type != nativeType then
    shown := [← fresh nativeType]
    push "encode" [("input", toJson name), ("outputs", toJson shown)]
  push "impact" [("guard", toJson (fieldImmediate 1)), ("inputs", toJson shown)]

/-- Add a row with one result and expose the result. -/
private def result (op type : String) (fields : List (String × Json)) : Draw String := do
  let output ← fresh type
  push op (fields ++ [("output", toJson output)])
  expose output type
  return output

private def produce (op type : String) (fields : List (String × Json)) : Draw Unit := do
  let _ ← result op type fields

/-- A name of the wanted type, or a constant where the type has one. -/
private def pick (type : String) : Draw String := do
  let found := (← get).pool.filter (·.2 == type)
  if type == nativeType && (found.isEmpty || (← oneIn 4)) then
    return fieldImmediate (← number)
  if found.isEmpty then
    if type == "Bool" then
      return ← result "load_constant" type
        [("type", toJson type), ("encoding", toJson [fieldImmediate (← below 2)])]
    if type == scalarType then
      return ← result "jubjub_scalar_from_native" type
        [("native", toJson (fieldImmediate (← number)))]
    return ← result "to_bytes" (bytesType 32) [("input", toJson (fieldImmediate (← number)))]
  return (← choose found).1

/-- A field element that is zero or one, except for a few that are neither. -/
private def pickBit : Draw String := do
  if ← oneIn 40 then pick nativeType else
  let mut bits := #[fieldImmediate (← below 2)]
  for (name, type) in (← get).pool do
    if type == nativeType then
      if let some (.native value) ← valueOf name then
        if value < 2 then bits := bits.push name
  choose bits

/-- Rarely a name of another type, for rows whose operand types are checked. -/
private def pickLoose (type : String) : Draw String := do
  let pool := (← get).pool
  if !pool.isEmpty && (← oneIn 60) then return (← choose pool).1 else pick type

private def anyType : Draw String := do
  return ((← get).pool[← below (← get).pool.size]?.map (·.2)).getD nativeType

private def anyBytes : Draw String := do
  let found := (← get).pool.filter (·.2.startsWith "Bytes<")
  if found.isEmpty then pick (bytesType 32) else return (← choose found).1

private def two (op type result : String) : Draw Unit := do
  let left ← pickLoose type
  produce op result [("a", toJson left), ("b", toJson (← pickLoose type))]

/-- A bit count around the size of a value. -/
private def bitsNear (text : String) : Draw Nat := do
  let size := match ← valueOf text with
    | some (.native value) => if value = 0 then 0 else value.log2 + 1
    | _ => 8
  if ← oneIn 40 then return 250 + (← below 8)
  if ← oneIn 25 then return size - 1
  return size + (← below 3)

/-- Add one operation the evaluator models. -/
private def operation (choice : Nat) : Draw Unit := do
  match choice with
  | 0 | 1 =>
    let left ← pick nativeType
    produce (if choice = 0 then "add" else "mul") nativeType
      [("a", toJson left), ("b", toJson (← pick nativeType))]
  | 2 =>
    let type := if ← oneIn 3 then "Bool" else nativeType
    produce "neg" type [("a", toJson (← pick type))]
  | 3 => produce "not" nativeType [("a", toJson (← pickBit))]
  | 4 =>
    let inputs ← (List.range (← below 4)).mapM fun _ => pickLoose "Bool"
    let inputs ← if inputs.isEmpty && !(← oneIn 20) then pure [← pick "Bool"] else pure inputs
    produce (← choose #["and", "or", "xor"]) "Bool" [("inputs", toJson inputs)]
  | 5 => two "test_eq" (← anyType) nativeType
  | 6 =>
    let type ← anyType
    let bit ← pickBit
    let left ← pick type
    produce "cond_select" type [("bit", toJson bit), ("a", toJson left),
      ("b", toJson (← pickLoose type))]
  | 7 =>
    let type ← anyType
    produce "copy" type [("val", toJson (← pick type))]
  | 8 =>
    let left ← pickLoose nativeType
    let right ← pickLoose nativeType
    let bits := max (← bitsNear left) (← bitsNear right)
    produce "less_than" nativeType [("a", toJson left), ("b", toJson right), ("bits", toJson bits)]
  | 9 =>
    let value ← pickLoose nativeType
    produce "jubjub_scalar_from_native" scalarType [("native", toJson value)]
  | 10 =>
    let packed := (← get).packed
    if packed.isEmpty then return
    let (length, chunks) ← choose packed
    let length ← if ← oneIn 30 then pure (length - 1) else pure length
    let chunks ← if ← oneIn 30 then pure (chunks ++ [fieldImmediate 0]) else pure chunks
    let chunks ← if ← oneIn 30 then
        pure (chunks.dropLast ++ [← pick nativeType]) else pure chunks
    if 0 < length then
      produce "bytes_from_natives" (bytesType length)
        [("inputs", toJson chunks), ("len", toJson length)]
  | 11 =>
    let bytes ← anyBytes
    let length ← lengthOf bytes
    let start ← below length
    let count := 1 + (← below (length - start)) + (if ← oneIn 30 then 70 else 0)
    produce "slice" (bytesType count)
      [("bytes", toJson bytes), ("start", toJson start), ("len", toJson count)]
  | 12 =>
    let left ← anyBytes
    let right ← anyBytes
    let count := (← lengthOf left) + (← lengthOf right)
    if count ≤ 200 then
      produce "concat" (bytesType count) [("inputs", toJson [left, right])]
  | 13 =>
    let bytes ← anyBytes
    produce "reverse" (bytesType (← lengthOf bytes)) [("bytes", toJson bytes)]
  | 14 =>
    let bytes ← anyBytes
    let index := (← below (← lengthOf bytes)) + (if ← oneIn 30 then 200 else 0)
    produce "nth" "Byte" [("bytes", toJson bytes), ("index", toJson index)]
  | 15 =>
    let type := if ← oneIn 2 then nativeType else scalarType
    produce "to_bytes" (bytesType 32) [("input", toJson (← pick type))]
  | 16 =>
    let type := if ← oneIn 2 then nativeType else scalarType
    produce "from_bytes" type [("type", toJson type), ("bytes", toJson (← anyBytes))]
  | 17 =>
    let type ← anyType
    let left ← pick type
    let right ← if ← oneIn 25 then pickLoose type else pure left
    push "constrain_eq" [("a", toJson left), ("b", toJson right)]
  | 18 =>
    let value ← pickLoose nativeType
    push "constrain_bits" [("val", toJson value), ("bits", toJson (← bitsNear value))]
  | 19 =>
    let inputs ← (List.range (1 + (← below 3))).mapM fun _ => do pick (← anyType)
    push "impact" [("guard", toJson (← pickBit)), ("inputs", toJson inputs)]
  | 20 => push "constrain_to_boolean" [("val", toJson (← pickBit))]
  | _ =>
    let value ← pickBit
    let bit ← valueOf value
    if bit == some (.native 1) || (← oneIn 12) then push "assert" [("cond", toJson value)]

private def operations : Nat := 22

/-- The canonical encoding of a random value, rarely changed to a wrong one. -/
private def encoding (type : String) (length : Nat) : Draw (List Nat) := do
  let broken ← oneIn 60
  if type == "Bool" then return [(← below 2) + if broken then 2 else 0]
  if type == "Byte" then return [(← below 256) + if broken then 256 else 0]
  if type == scalarType then
    return [(← number) % scalarOrder + if broken then scalarOrder else 0]
  if type == nativeType then return [← number]
  let bytes ← (List.range length).mapM fun _ => below 256
  let chunks := natives (chunkValues bytes)
  if broken then
    return chunks.dropLast ++ [chunks.getLastD 0 + 256 ^ (length - 31 * (chunks.length - 1))]
  return chunks

/-- Read one input. A guard that is off leaves its stream alone. -/
private def input : Draw Unit := do
  let length ← if ← oneIn 2 then choose #[1, 30, 31, 32, 33, 62, 63] else pure (1 + (← below 70))
  let type ← choose #[nativeType, "Bool", "Byte", scalarType, bytesType length]
  let guarded ← oneIn 3
  let guard ← if guarded then pickBit else pure ""
  let active := !guarded || (← valueOf guard) == some (.native 1)
  let values ← if active then encoding type length else pure []
  let open_ ← oneIn 2
  modify fun draft => if open_ then {draft with
      publicStream := draft.publicStream ++ values
      machine.publicStream := draft.machine.publicStream ++ values}
    else {draft with
      privateStream := draft.privateStream ++ values
      machine.privateStream := draft.machine.privateStream ++ values}
  let output ← fresh type
  push (if open_ then "public_input" else "private_input")
    [("type", toJson type), ("guard", if guarded then toJson guard else .null),
      ("output", toJson output)]

/-- One program: inputs first, then operations. Every value is exposed once it exists. -/
private def program : Draw Unit := do
  for _ in List.range (3 + (← below 6)) do
    unless (← get).stopped do input
  for (name, type) in (← get).pool do
    unless (← get).stopped do expose name type
  for _ in List.range (6 + (← below 20)) do
    unless (← get).stopped do operation (← below operations)

private def draw (seed : Nat) : Draft := (program.run {seed}).2

/-- Whether a program shows a name through an `impact` that always runs, as
itself or as the field elements that encode it. -/
private def shows (draft : Draft) (name : String) : _root_.Bool :=
  let text (row : Json) (field : String) := (row.getObjValAs? String field).toOption
  let texts (row : Json) (field : String) : List String :=
    (row.getObjValAs? (List String) field).toOption.getD []
  let rows := draft.rows.toList
  let shown := rows.flatMap fun row =>
    if opcode row == some "impact" && text row "guard" == some (fieldImmediate 1)
    then texts row "inputs" else []
  let encoded := rows.any fun row =>
    let field := match opcode row with
      | some "encode" => "input"
      | some "bytes_into_natives" => "bytes"
      | _ => ""
    text row field == some name && (texts row "outputs").all shown.contains
  shown.contains name || encoded

-- Every name in a program that finishes is exposed.
#guard (List.range 300).all fun seed =>
  let draft := draw seed
  draft.stopped || draft.pool.all fun (name, _) => shows draft name

private def fieldTexts (values : List Nat) : Json := toJson (values.map fieldImmediate)

/-- The rows, the streams and what the program shows. `stopped` says that the
last row fails. The rows before it then leave `unread` in the streams. -/
private def case (seed : Nat) : Json :=
  let draft := draw seed
  .mkObj [("seed", toJson seed), ("instructions", .arr draft.rows),
    ("public", fieldTexts draft.publicStream), ("private", fieldTexts draft.privateStream),
    ("shown", fieldTexts draft.shown.toList), ("stopped", toJson draft.stopped),
    ("unread", toJson [draft.machine.publicStream.length, draft.machine.privateStream.length])]

/-- Which operations a batch runs, and which of them stop a program in it. -/
private def coverage (count : Nat) : List String × List String := Id.run do
  let mut ran := []
  let mut stopped := []
  for seed in List.range count do
    let draft := draw seed
    let ops := draft.rows.toList.filterMap opcode
    ran := ops.foldl (fun ran op => ran.insert op) ran
    if draft.stopped then stopped := stopped.insert (ops.getLastD "")
  return (ran, stopped)

/-- Every operation `nativeRows` models, but `output`, which only names results. -/
private def modelled : List String := ["add", "mul", "neg", "not", "and", "or", "xor", "test_eq",
  "cond_select", "copy", "less_than", "jubjub_scalar_from_native", "load_constant", "encode",
  "bytes_from_natives", "bytes_into_natives", "slice", "concat", "reverse", "nth", "to_bytes",
  "from_bytes", "constrain_eq", "constrain_bits", "constrain_to_boolean", "assert", "impact",
  "public_input", "private_input"]

/-- The operations that can fail on a value or a type the programs give them. -/
private def failing : List String := ["not", "and", "or", "xor", "test_eq", "cond_select",
  "less_than", "bytes_from_natives", "slice", "nth", "constrain_eq", "constrain_bits",
  "constrain_to_boolean", "assert", "impact", "public_input", "private_input"]

#guard let (ran, stopped) := coverage 1000
  modelled.all ran.contains && ran.all modelled.contains && failing.all stopped.contains

-- The executor calls byte strings of different lengths unequal. It does not stop.
#guard arithmeticRow "test_eq" {}
  {a := some [.bytes 1 [0]], b := some [.bytes 2 [0, 0]]} == some [.native 0]

def cases (count : Nat) : IO Unit := do
  for seed in List.range count do IO.println (case seed).compress

end ReuseEvaluatorTests

def main (arguments : List String) : IO UInt32 := do
  let some count := arguments.head?.bind (·.toNat?)
    | IO.eprintln "usage: ReuseEvaluator COUNT"; return 2
  ReuseEvaluatorTests.cases count
  return 0
