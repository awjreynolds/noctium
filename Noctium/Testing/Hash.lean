import Noctium.Testing.Point

namespace Noctium.Testing.Hash

abbrev Table := Native.Table
abbrev Pending := Native.Pending
abbrev Fetch := Native.Fetch

def unavailable := "missing or incompatible native test hash implementation"

private def revision := "e95ea686c5c586be7607af360b24f8e296cf6114"

def decode (response : String) : Except String Nat := do
  let [pin, digest] := response.splitOn " " | throw unavailable
  unless pin == revision do throw unavailable
  let some value := digest.toNat? | throw unavailable
  unless toString value == digest && value < Field.modulus do throw unavailable
  return value

def decodeReply (request : Native.Request) (response : String) : Except String (List Nat) := do
  if request.operation == "hash" then return [← decode response]
  Native.decodePoint revision request.operation response

private def lookup (table : Table) (fields : List Nat) : Except String Nat := do
  let [value] ← Native.lookup table "hash" fields | throw unavailable
  return value

def supply (ctx : EvalContext) (table : Table) : EvalContext :=
  { ctx with jubjub := Native.oracle table, transientHash := lookup table,
             poseidon2 := fun domain left right => lookup table [domain, left, right] }

def capture (result : Except String α) : Pending (Except String α) := do
  if let .error reason := result then
    if reason.startsWith Native.requestPrefix then
      let .ok fields := Lean.Json.parse (reason.drop Native.requestPrefix.length).toString >>= Lean.fromJson? (α := Native.Request)
        | return .error unavailable
      throw fields
  return result

def resolve (fetch : Fetch) (evaluate : Table → Pending α) : IO α := do
  let mut table : Table := {}
  repeat
    match evaluate table with
    | .ok value => return value
    | .error fields =>
      if table.contains fields then throw (IO.userError unavailable)
      table := table.insert fields (← fetch fields)
  throw (IO.userError unavailable)

def offline (value : Pending (Except String α)) : Except String α :=
  value.toOption.getD (.error unavailable)

end Noctium.Testing.Hash
