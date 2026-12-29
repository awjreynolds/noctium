import Noctium.Semantics.Values

namespace Noctium.Testing.Hash

abbrev Table := Std.HashMap (List Nat) Nat
abbrev Pending := Except (List Nat)
structure Session where
  fetch : List Nat → IO Nat
  answers : IO.Ref Table

def unavailable := "missing or incompatible native test hash implementation"

private def revision := "e95ea686c5c586be7607af360b24f8e296cf6114"

def decode (response : String) : Except String Nat := do
  let [pin, digest] := response.splitOn " " | throw unavailable
  unless pin == revision do throw unavailable
  let some value := digest.toNat? | throw unavailable
  unless toString value == digest && value < Field.modulus do throw unavailable
  return value

private def requestPrefix := "native test hash request "

private def lookup (table : Table) (fields : List Nat) : Except String Nat := do
  if fields.any (· ≥ Field.modulus) then throw "noncanonical test hash input"
  let some value := table[fields]? | throw (requestPrefix ++ (Lean.toJson fields).compress)
  return value

def supply (ctx : EvalContext) (table : Table) : EvalContext :=
  { ctx with transientHash := lookup table,
             poseidon2 := fun domain left right => lookup table [domain, left, right] }

def capture (result : Except String α) : Pending (Except String α) := do
  if let .error reason := result then
    if reason.startsWith requestPrefix then
      let .ok fields := Lean.Json.parse (reason.drop requestPrefix.length).toString >>= Lean.fromJson? (α := List Nat)
        | return .error unavailable
      throw fields
  return result

def resolve (session : Session) (evaluate : Table → Pending α) : IO α := do
  let mut table ← session.answers.get
  repeat
    match evaluate table with
    | .ok value => return value
    | .error fields =>
      if table.contains fields then throw (IO.userError unavailable)
      table := table.insert fields (← session.fetch fields)
      session.answers.set table
  throw (IO.userError unavailable)

def offline (value : Pending (Except String α)) : Except String α :=
  value.toOption.getD (.error "sequences and localnet cannot compute poseidon2 or transientHash. Use a unit test with noctium test.")

end Noctium.Testing.Hash
