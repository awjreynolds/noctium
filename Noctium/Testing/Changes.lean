import Noctium.Semantics
import Noctium.Testing.Point

namespace Noctium.Testing

private def otherValues : Value → List Value
  | .jubjubScalar n => [.jubjubScalar 0, .jubjubScalar 1, .jubjubScalar ((n + 1) % Jubjub.scalarOrder)]
  | .jubjubPoint .. => [.jubjubPoint 0 1, Native.generator]
  | .native n => [n + 1, n + Field.modulus - 1, 0].map fun m => .native (m % Field.modulus)
  | .bool b => [.bool !b]
  | .uint maximum n => ([n + 1, n - 1, 0, maximum].filter (· ≤ maximum)).map (.uint maximum)
  | .bytes size values =>
    let raise := fun i => values.modify i fun b => (b + 1) % 256
    let chunkStarts := (List.range ((size + 30) / 31)).map (· * 31)
    (chunkStarts ++ [size - 1]).eraseDups.map fun i => .bytes size (raise i)
  | .opaqueString text =>
    let start := String.ofList text.toList.dropLast
    (["", start ++ "a", start ++ "b"].filter (· != text)).map .opaqueString
  | _ => []

private def raised (amount : Nat) : Value → Value
  | .native n => .native ((n + amount) % Field.modulus)
  | .uint maximum n => .uint maximum (min (n + amount) maximum)
  | value => value

private def lowered : Value → Value
  | .native n => .native ((n + Field.modulus - 1) % Field.modulus)
  | .uint maximum n => .uint maximum (n - 1)
  | value => value

private def farStep (values : List Value) : Nat :=
  values.foldl (fun step value => match value with
    | .uint maximum _ => min step (maximum / 4)
    | _ => step) (2 ^ 64)

def least : Value → Value
  | .native _ => .native 0
  | .uint maximum _ => .uint maximum 0
  | .opaqueString _ => .opaqueString ""
  | value => value

def changedInputs (inputs : EvalEnv) : List (List String × EvalEnv) :=
  let replace := fun (names : List String) (change : Value → Value) =>
    inputs.map fun (name, value) => (name, if names.contains name then change value else value)
  let single := inputs.flatMap fun (name, value) =>
    (otherValues value).map fun other => ([name], replace [name] fun _ => other)
  let names := inputs.map Prod.fst
  let few := names.take 8
  let pairs := few.flatMap fun a => (few.filter (a < ·)).map fun b => [a, b]
  let several := (names :: pairs).flatMap fun group =>
    let far := farStep ((inputs.filter (group.contains ·.1)).map Prod.snd)
    [raised 1, lowered, raised far].map fun move => (group, replace group move)
  ((single ++ several).filter fun (_, changed) => changed != inputs).eraseDups

private def eachOther (change : α → List α) : List α → List (List α)
  | [] => []
  | first :: rest => (change first).map (· :: rest) ++ (eachOther change rest).map (first :: ·)

private def otherTrees : Nat → LedgerValue → List LedgerValue
  | _, .scalar value => (otherValues value).map .scalar
  | _, .composite type fields => (eachOther otherValues fields).map (.composite type)
  | _, .list (_ :: rest) => [.list rest]
  | depth + 1, .map entries =>
    let few := entries.take 2
    let rest := entries.drop 2
    let changed := eachOther (fun (key, child) => (otherTrees depth child).map (key, ·)) few
    (changed ++ few.map (fun row => few.filter (· != row))).map fun some => .map (some ++ rest)
  | _, _ => []

def changedStates (state : LedgerState) : List (String × LedgerState) :=
  let one := fun {α : Type} (change : α → List α) (fields : List (String × α)) =>
    fields.flatMap fun (name, _) =>
      (eachOther (fun (other, value) =>
        if other == name then (change value).map (other, ·) else []) fields).map (name, ·)
  let maps := fun (entries : List (Value × Value)) =>
    eachOther (fun (key, value) => (otherValues value).map (key, ·)) (entries.take 2)
      |>.map (· ++ entries.drop 2) |>.append [entries.drop 1]
  ((one otherValues state.cells).map fun (name, cells) => (name, { state with cells })) ++
  ((one maps state.maps).map fun (name, maps) => (name, { state with maps })) ++
  ((one (otherTrees 3) state.trees).map fun (name, trees) => (name, { state with trees }))

def changedFields (before start : LedgerState) : String :=
  let names := fun {α : Type} [BEq α] (xs ys : List (String × α)) =>
    xs.filterMap fun (name, value) => if ys.lookup name == some value then none else some name
  let fields := names before.cells start.cells ++ names before.maps start.maps ++ names before.trees start.trees
  if fields.isEmpty then "state" else String.intercalate ", " fields

end Noctium.Testing
