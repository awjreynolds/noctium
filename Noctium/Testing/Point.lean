import Noctium.NativeExpression
import Noctium.Semantics.Values

namespace Noctium.Testing.Native

structure Request where
  operation : String
  fields : List Nat
  deriving BEq, Hashable, Lean.ToJson, Lean.FromJson

abbrev Table := Std.HashMap Request (List Nat)
abbrev Pending := Except Request
abbrev Fetch := Request → IO (List Nat)

def requestPrefix := "native test request "

def lookup (table : Table) (operation : String) (fields : List Nat) : Except String (List Nat) := do
  if fields.any (· ≥ Field.modulus) then throw "noncanonical test hash input"
  let key := Request.mk operation fields
  let some values := table[key]? | throw (requestPrefix ++ (Lean.toJson key).compress)
  return values

def generator := Value.jubjubPoint
  28336281903124990867587793011069573392383982287722241916350956173377953689573
  39385640392217313770878525135509063452020585410343666726093009378539878503883

def invalidPoint := "invalid or unavailable native Jubjub point"

def decodePoint (revision operation response : String) : Except String (List Nat) := do
  if operation == "point" && response == revision ++ " point invalid" then return []
  let [pin, op, x, y] := response.splitOn " " | throw invalidPoint
  unless pin == revision && op == operation do throw invalidPoint
  [x, y].mapM fun field => do
    let some n := field.toNat? | throw invalidPoint
    unless toString n == field && n < Field.modulus do throw invalidPoint
    return n

private def point (table : Table) (op : String) (fields : List Nat) : Except String (Nat × Nat) := do
  let result ← lookup table op fields
  if result.isEmpty && op == "point" then throw "no such point"
  let [x, y] := result | throw invalidPoint
  return (x, y)

def oracle (table : Table) : JubjubOracle := {
  pointValid := fun (x, y) => do
    unless (← point table "point" [x, y]) == (x, y) do throw invalidPoint
  fromCoordinates := fun x y => do
    let result ← point table "point" [x, y]
    unless result == (x, y) do throw invalidPoint
    return result
  mulGenerator := fun n => point table "generator" [n]
  mul := fun (x, y) n => point table "multiply" [x, y, n]
  neg := fun (x, y) => point table "negate" [x, y]
  add := fun (x, y) (u, v) => point table "add" [x, y, u, v]
}

def validatePoints (ctx : EvalContext) (inputs : EvalEnv) : Except String Unit := do
  for (_, value) in inputs do
    match value with
    | .jubjubPoint x y => discard (checkedJubjubPoint ctx (x, y))
    | .jubjubScalar n => unless n < Jubjub.scalarOrder do throw "invalid Jubjub scalar"
    | _ => pure ()

def pointJson : Value → Except String Lean.Json
  | .jubjubScalar n => pure (Lean.Json.mkObj [("kind", .str "jubjubScalar"), ("value", .str (toString n))])
  | .jubjubPoint x y => pure (Lean.Json.mkObj [("kind", .str "jubjubPoint"),
      ("x", .str (toString x)), ("y", .str (toString y))])
  | _ => throw "unsupported native replay scalar"

end Noctium.Testing.Native
