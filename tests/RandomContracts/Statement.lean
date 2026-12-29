import tests.RandomContracts.Expression
import tests.RandomContracts.State

namespace RandomContracts
open Noctium (Ty)

structure Procedure where
  name : String
  parameters : List Ty

structure Body where
  scope : Scope
  fields : List Field
  procedures : List Procedure := []
  fuel : Nat := 2
  shared : Bool := false
  nested : Bool := false

abbrev Lines := List String

private def Body.shown (body : Body) (type : Ty) : Gen String :=
  return (← assignable body.scope type body.fuel).published.tree.text

private def Body.test (body : Body) : Gen String :=
  return (← exact body.scope .bool body.fuel).published.tree.text

private def comparison (scope : Scope) : Gen (Typed .bool) := do
  let known := scope.unsigned
  if known.isEmpty then return ← exact scope .bool 1
  let left ← pick known
  return Typed.order (← pick orders) left.2 (Typed.literal (← edge left.1))

private def Body.claim (body : Body) : Gen String := do
  match ← below 3 with
  | 0 => body.test
  | 1 => return (← comparison body.scope).published.tree.text
  | _ => do
    let first ← comparison body.scope
    let second ← exact body.scope .bool body.fuel
    return (Typed.gate .disjunction first second).published.tree.text

private def Body.bound (body : Body) (name : String) (type : Ty) : Body :=
  {body with scope := body.scope.with name type false}

private def guarded (body : Body) (line : String) : Gen String := do
  if !body.shared && (← oneIn 3) then return s!"when {← body.test} {line}" else return line

private def chooseField (body : Body) (wanted : Shape → Bool) : Gen (Option Field) :=
  pick ((body.fields.filter fun item => wanted item.shape && (!body.shared || item.shape.simple)).map some)

abbrev Step := Gen (Lines × Body)

private def nothing (body : Body) : Step := return ([], body)

private def cellStep (body : Body) (name : String) (type : Ty) : Step := do
  if ← oneIn 2 then
    return ([← guarded body s!"write {name} := {← body.shown type}"], body)
  let result ← fresh "r"
  return ([← guarded body s!"read {name} as {result}"], body.bound result type)

private def mapStep (body : Body) (name : String) (key value : Ty) : Step := do
  let place := s!"{name}[{← body.shown key}]"
  match ← weighted [(3, 0), (3, 1), (1, 2), (1, 3), (1, 4), (1, 5), (if body.nested then 0 else 1, 6)] with
  | 0 => do
    let known ← fresh "known"
    let found ← fresh "r"
    let lines := [s!"member {place} as {known}", s!"when {known} read {place} as {found}"]
    return (lines, (body.bound known .bool).bound found value)
  | 1 => return ([← guarded body s!"insert {place} := {← body.shown value}"], body)
  | 2 => return ([← guarded body s!"remove {place}"], body)
  | 3 => do
    let found ← fresh "r"
    return ([← guarded body s!"read {place} as {found}"], body.bound found value)
  | 4 => do
    let count ← fresh "size"
    return ([← guarded body s!"size {name} as {count}"], body.bound count (.uint (2 ^ 64 - 1)))
  | 5 => do
    let vacant ← fresh "empty"
    return ([← guarded body s!"isEmpty {name} as {vacant}"], body.bound vacant .bool)
  | _ => return ([s!"assert missing({place}), \"entry present\""], body)

private def setStep (body : Body) (name : String) (key : Ty) : Step := do
  let place := s!"{name}[{← body.shown key}]"
  match ← weighted [(3, 0), (2, 1), (1, 2), (1, 3), (1, 4)] with
  | 0 => return ([← guarded body s!"insert {place}"], body)
  | 1 => do
    let known ← fresh "known"
    return ([← guarded body s!"member {place} as {known}"], body.bound known .bool)
  | 2 => return ([← guarded body s!"remove {place}"], body)
  | 3 => do
    let count ← fresh "size"
    return ([← guarded body s!"size {name} as {count}"], body.bound count (.uint (2 ^ 64 - 1)))
  | _ => return ([← guarded body s!"reset {name}"], body)

private def counterStep (body : Body) (name : String) : Step := do
  let large := Ty.uint (2 ^ 64 - 1)
  let shared := body.shared
  match ← weighted [(1, 0), (2, 1), (1, 2), (if shared then 0 else 1, 3), (if shared then 0 else 1, 4),
      (1, 5), (1, 6)] with
  | 0 => do
    let count ← fresh "r"
    return ([← guarded body s!"read {name} as {count}"], body.bound count large)
  | 1 => return ([← guarded body s!"increment {name} by {← body.shown (.uint 65535)}"], body)
  | 2 => return ([← guarded body s!"decrement {name} by {← body.shown (.uint 65535)}"], body)
  | 3 => return ([← guarded body s!"reset {name}"], body)
  | 4 => do
    let less ← fresh "less"
    let line := s!"counterLessThan {name} against {← body.shown large} as {less}"
    return ([← guarded body line], body.bound less .bool)
  | 5 => return ([← guarded body s!"raise {name} to {← body.shown large}"], body)
  | _ => return ([← guarded body s!"lower {name} to {← body.shown large}"], body)

private def nestedStep (body : Body) (name : String) (outer inner value : Ty) : Step := do
  let parent := s!"{name}[{← body.shown outer}]"
  let place := s!"{parent}[{← body.shown inner}]"
  match ← weighted [(3, 0), (3, 1), (1, 2), (1, 3), (1, 4), (1, 5)] with
  | 0 => do
    let known ← fresh "known"
    let present ← fresh "known"
    let found ← fresh "r"
    let lines := [s!"member {parent} as {known}", s!"when {known} member {place} as {present}",
      s!"when {present} read {place} as {found}"]
    return (lines, ((body.bound known .bool).bound present .bool).bound found value)
  | 1 => do
    let known ← fresh "known"
    let stored ← body.shown value
    return ([s!"member {parent} as {known}", s!"if {known} then \{ } else \{ insertDefault {parent} }",
      s!"insert {place} := {stored}"], body.bound known .bool)
  | 2 => return ([← guarded body s!"insertDefault {parent}"], body)
  | 3 => return ([← guarded body s!"remove {place}"], body)
  | 4 => do
    let count ← fresh "size"
    return ([← guarded body s!"size {parent} as {count}"], body.bound count (.uint (2 ^ 64 - 1)))
  | _ => return ([← guarded body s!"remove {parent}"], body)

private def listStep (body : Body) (name : String) (first second : Ty) : Step := do
  match ← weighted [(3, 0), (1, 1), (1, 2), (1, 3), (1, 4)] with
  | 0 => do
    let line := s!"pushFront {name} := fields({← body.shown first}, {← body.shown second})"
    return ([← guarded body line], body)
  | 1 => return ([← guarded body s!"popFront {name}"], body)
  | 2 => do
    let count ← fresh "size"
    return ([← guarded body s!"length {name} as {count}"], body.bound count (.uint (2 ^ 64 - 1)))
  | 3 => do
    let front ← fresh "front"
    return ([← guarded body s!"head {name} as {front}"],
      (body.bound s!"{front}_first" first).bound s!"{front}_second" second)
  | _ => return ([← guarded body s!"reset {name}"], body)

private def recordStep (body : Body) (name : String) (first second : Ty) : Step := do
  if ← oneIn 2 then
    return ([s!"write {name} := fields({← body.shown first}, {← body.shown second})"], body)
  let result ← fresh "r"
  return ([← guarded body s!"read {name} as {result}"],
    (body.bound s!"{result}_first" first).bound s!"{result}_second" second)

private def stateStep (body : Body) : Step := do
  let some field ← chooseField body fun _ => true | nothing body
  match field.shape with
  | .cell type => cellStep body field.name type
  | .map key value => mapStep body field.name key value
  | .set key => setStep body field.name key
  | .counter => counterStep body field.name
  | .nested outer inner value => nestedStep body field.name outer inner value
  | .sequence first second => listStep body field.name first second
  | .record first second => recordStep body field.name first second

private def localStep (body : Body) : Step := do
  let type ← scalarType
  let value ← exact body.scope type body.fuel
  let name ← fresh "v"
  return ([s!"let {name} := {value.tree.text}"],
    {body with scope := body.scope.with name type value.secret})

private def callStep (body : Body) : Step := do
  let some procedure ← pick (body.procedures.map some) | stateStep body
  let mut lines := []
  let mut names := []
  for type in procedure.parameters do
    let name ← fresh "v"
    lines := lines ++ [s!"let {name} := {(← exact body.scope type body.fuel).published.tree.text}"]
    names := names ++ [name]
  return (lines ++ [s!"{procedure.name}({String.intercalate ", " names})"], body)

private def indented (lines : Lines) : Lines := lines.map ("  " ++ ·)

mutual

partial def statements (body : Body) (depth count : Nat) : Step := do
  let mut lines := []
  let mut current := body
  for _ in [0:count] do
    let (next, after) ← statement current depth
    lines := lines ++ next
    current := after
  return (lines, current)

partial def statement (body : Body) (depth : Nat) : Step := do
  let nested := if depth == 0 then 0 else 1
  match ← weighted [(8, 0), (2, 1), (2, 2), (2 * nested, 3), (nested, 4),
      (if body.procedures.isEmpty then 0 else 2, 5)] with
  | 0 => stateStep body
  | 1 => localStep body
  | 2 => return ([← guarded body s!"assert {← body.claim}, \"assertion {← below 9}\""], body)
  | 3 => do
    let test ← body.test
    let inner := {body with nested := true}
    let (yes, _) ← statements inner (depth - 1) (← below 3)
    let (no, _) ← statements inner (depth - 1) (← below 3)
    return ([s!"if {test} then \{"] ++ indented yes ++ ["} else {"] ++ indented no ++ ["}"], body)
  | 4 => do
    let index ← fresh "i"
    let start ← below 3
    let (inner, _) ← statements {body.bound index .native with nested := true} (depth - 1) (1 + (← below 2))
    return ([s!"for {index} in {start} ..< {start + (← below 3)} do"] ++ indented inner ++ ["end"], body)
  | _ => callStep body

end

end RandomContracts
