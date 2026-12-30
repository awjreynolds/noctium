import tests.RandomContracts.Expression
import tests.RandomContracts.State
import tests.RandomContracts.World

namespace RandomContracts
open Noctium (Ty)

structure Procedure where
  name : String
  parameters : List Ty
  run : List Meaning → Act := fun _ => .lose

structure Body where
  scope : Scope
  fields : List Field
  procedures : List Procedure := []
  fuel : Nat := 2
  shared : Bool := false
  nested : Bool := false
  act : Act := id

abbrev Lines := List String

structure Shown where
  text : String
  meaning : Known

private def Shown.of (value : Typed type) : Shown := ⟨value.published.tree.text, value.meaning⟩

private def Body.shown (body : Body) (type : Ty) : Gen Shown :=
  return .of (← assignable body.scope.plain type body.fuel)

private def Body.test (body : Body) : Gen Shown := return .of (← exact body.scope .bool body.fuel)

private def comparison (scope : Scope) : Gen (Typed .bool) := do
  let known := scope.unsigned
  if known.isEmpty then return ← exact scope .bool 1
  let left ← pick known
  return Typed.order (← pick orders) left.2 (Typed.literal (← edge left.1))

private def Body.claim (body : Body) : Gen Shown := do
  match ← below 3 with
  | 0 => body.test
  | 1 => return .of (← comparison body.scope)
  | _ => do
    let first ← comparison body.scope.plain
    let second ← exact body.scope.plain .bool body.fuel
    return .of (Typed.gate .disjunction first second)

abbrev Results := List (String × Ty)

private def zeroOf : Ty → Meaning
  | .bytes length => .bytes (List.replicate length 0)
  | _ => .number 0

private def zeros (results : Results) : Act :=
  .bindAll (results.map fun (name, type) => (name, zeroOf type))

private def Body.next (body : Body) (results : Results) (act : Act) : Body :=
  let scope := results.foldl (fun scope (name, type) => scope.with name type false) body.scope
  {body with scope, act := body.act.after act}

abbrev Step := Gen (Lines × Body)

private def under (body : Body) (condition line : String) (meaning : Known) (results : Results)
    (act : Act) : Lines × Body :=
  ([s!"when {condition} {line}"], body.next results (.branch meaning act (zeros results)))

private def always (body : Body) (line : String) (results : Results) (act : Act) : Lines × Body :=
  ([line], body.next results act)

private def guarded (body : Body) (line : String) (results : Results) (act : Act) : Step := do
  if !body.shared && (← oneIn 3) then
    let test ← body.test
    return under body test.text line test.meaning results act
  return always body line results act

private def chain (steps : List (Body → Lines × Body)) (body : Body) : Lines × Body :=
  steps.foldl (fun (lines, body) step => let (more, body) := step body; (lines ++ more, body))
    ([], body)

private def named (name : String) : Known := fun names => (names.lookup name).getD .unknown

private def large : Ty := .uint (2 ^ 64 - 1)

private def amounts (body : Body) (line name field : String) : Step :=
  guarded body line [(name, large)] (.fetch field fun held => .bind name (.number held.size))

private def firstLeaf : Held → Meaning
  | .leaves (value :: _) => value
  | _ => .unknown

private def cellStep (body : Body) (name : String) (type : Ty) : Step := do
  if ← oneIn 2 then
    let value ← body.shown type
    return ← guarded body s!"write {name} := {value.text}" []
      (.given value.meaning fun held => .store name (.leaves [held]))
  let result ← fresh "r"
  guarded body s!"read {name} as {result}" [(result, type)]
    (.fetch name fun held => .bind result (firstLeaf held))

private def memberAct (name : String) (key : Known) (result : String) : Act :=
  .given key fun key => .fetch name fun held => .bind result (.flag (held.find key).isSome)

private def readAct (name : String) (key : Known) (result : String) : Act :=
  .given key fun key => .fetch name fun held => match held.find key with
    | some found => .bind result (firstLeaf found)
    | none => .refuse

private def mapStep (body : Body) (name : String) (keyType value : Ty) : Step := do
  let key ← body.shown keyType
  let place := s!"{name}[{key.text}]"
  match ← weighted [(3, 0), (3, 1), (1, 2), (1, 3), (1, 4), (1, 5), (if body.nested then 0 else 1,
      6)] with
  | 0 => do
    let known ← fresh "known"
    let found ← fresh "r"
    return chain [
      fun body => always body s!"member {place} as {known}" [(known, .bool)]
        (memberAct name key.meaning known),
      fun body => under body known s!"read {place} as {found}" (named known) [(found, value)]
        (readAct name key.meaning found)] body
  | 1 => do
    let stored ← body.shown value
    guarded body s!"insert {place} := {stored.text}" [] (.givenAll [key.meaning, stored.meaning] fun
      | [key, stored] => .update name fun held => some (held.put key (.leaves [stored]))
      | _ => .lose)
  | 2 =>
    guarded body s!"remove {place}" []
      (.given key.meaning fun key => .update name fun held => some (held.drop key))
  | 3 => do
    let found ← fresh "r"
    guarded body s!"read {place} as {found}" [(found, value)] (readAct name key.meaning found)
  | 4 => do
    let count ← fresh "size"
    amounts body s!"size {name} as {count}" count name
  | 5 => do
    let vacant ← fresh "empty"
    guarded body s!"isEmpty {name} as {vacant}" [(vacant, .bool)]
      (.fetch name fun held => .bind vacant (.flag (held.size == 0)))
  | _ =>
    return always body s!"assert missing({place}), \"entry present\"" []
      (.given key.meaning fun key => .fetch name fun held =>
        if (held.find key).isSome then .refuse else id)

private def setStep (body : Body) (name : String) (keyType : Ty) : Step := do
  let key ← body.shown keyType
  let place := s!"{name}[{key.text}]"
  match ← weighted [(3, 0), (2, 1), (1, 2), (1, 3), (1, 4)] with
  | 0 =>
    guarded body s!"insert {place}" []
      (.given key.meaning fun key => .update name fun held => some (held.put key (.leaves [])))
  | 1 => do
    let known ← fresh "known"
    guarded body s!"member {place} as {known}" [(known, .bool)] (memberAct name key.meaning known)
  | 2 =>
    guarded body s!"remove {place}" []
      (.given key.meaning fun key => .update name fun held => some (held.drop key))
  | 3 => do
    let count ← fresh "size"
    amounts body s!"size {name} as {count}" count name
  | _ => guarded body s!"reset {name}" [] (.store name (.entries []))

private def counted (name : String) (amount : Known) (change : Nat → Nat → Option Nat) : Act :=
  .given amount fun
    | .number amount => .update name fun held =>
      (change held.number amount).map fun total => .leaves [.number total]
    | _ => .lose

private def counterStep (body : Body) (name : String) : Step := do
  let shared := body.shared
  match ← weighted [(1, 0), (2, 1), (1, 2), (if shared then 0 else 1, 3), (if shared then 0 else 1,
      4),
      (1, 5), (1, 6)] with
  | 0 => do
    let count ← fresh "r"
    guarded body s!"read {name} as {count}" [(count, large)]
      (.fetch name fun held => .bind count (firstLeaf held))
  | 1 => do
    let amount ← body.shown (.uint 65535)
    guarded body s!"increment {name} by {amount.text}" [] (counted name amount.meaning
        fun held more =>
      if held + more < 2 ^ 64 then some (held + more) else none)
  | 2 => do
    let amount ← body.shown (.uint 65535)
    guarded body s!"decrement {name} by {amount.text}" [] (counted name amount.meaning
        fun held less =>
      if less ≤ held then some (held - less) else none)
  | 3 => guarded body s!"reset {name}" [] (.store name (.leaves [.number 0]))
  | 4 => do
    let less ← fresh "less"
    let limit ← body.shown large
    guarded body s!"counterLessThan {name} against {limit.text} as {less}" [(less, .bool)]
      (.given limit.meaning fun
        | .number limit => .fetch name fun held => .bind less (.flag (held.number < limit))
        | _ => .lose)
  | 5 => do
    let limit ← body.shown large
    guarded body s!"raise {name} to {limit.text}" []
      (counted name limit.meaning fun held limit => some (max held limit))
  | _ => do
    let limit ← body.shown large
    guarded body s!"lower {name} to {limit.text}" []
      (counted name limit.meaning fun held limit => some (min held limit))

private def inner (name : String) (outer : Known) (next : Meaning → Held → Act) : Act :=
  .given outer fun outer => .fetch name fun held => match held.find outer with
    | some found => next outer found
    | none => .refuse

private def nestedStep (body : Body) (name : String) (outerType innerType value : Ty) : Step := do
  let outer ← body.shown outerType
  let key ← body.shown innerType
  let parent := s!"{name}[{outer.text}]"
  let place := s!"{parent}[{key.text}]"
  let clear : Act := .given outer.meaning fun outer =>
    .update name fun held => some (held.put outer (.entries []))
  match ← weighted [(3, 0), (3, 1), (1, 2), (1, 3), (1, 4), (1, 5)] with
  | 0 => do
    let known ← fresh "known"
    let present ← fresh "known"
    let found ← fresh "r"
    return chain [
      fun body => always body s!"member {parent} as {known}" [(known, .bool)]
        (memberAct name outer.meaning known),
      fun body => under body known s!"member {place} as {present}" (named known) [(present, .bool)]
        (inner name outer.meaning fun _ held => .given key.meaning fun key =>
          .bind present (.flag (held.find key).isSome)),
      fun body => under body present s!"read {place} as {found}" (named present) [(found, value)]
        (inner name outer.meaning fun _ held => .given key.meaning fun key =>
          match held.find key with
          | some item => .bind found (firstLeaf item)
          | none => .refuse)] body
  | 1 => do
    let known ← fresh "known"
    let stored ← body.shown value
    return chain [
      fun body => always body s!"member {parent} as {known}" [(known, .bool)]
        (memberAct name outer.meaning known),
      fun body => always body s!"if {known} then \{ } else \{ insertDefault {parent} }" []
        (.branch (named known) id clear),
      fun body => always body s!"insert {place} := {stored.text}" []
        (inner name outer.meaning fun outer held => .givenAll [key.meaning, stored.meaning] fun
          | [key, stored] => .update name fun whole =>
            some (whole.put outer (held.put key (.leaves [stored])))
          | _ => .lose)] body
  | 2 => guarded body s!"insertDefault {parent}" [] clear
  | 3 =>
    guarded body s!"remove {place}" [] (inner name outer.meaning fun outer held =>
      .given key.meaning fun key => .update name fun whole => some (whole.put outer
          (held.drop key)))
  | 4 => do
    let count ← fresh "size"
    guarded body s!"size {parent} as {count}" [(count, large)]
      (inner name outer.meaning fun _ held => .bind count (.number held.size))
  | _ =>
    guarded body s!"remove {parent}" []
      (.given outer.meaning fun outer => .update name fun held => some (held.drop outer))

private def listStep (body : Body) (name : String) (first second : Ty) : Step := do
  match ← weighted [(3, 0), (1, 1), (1, 2), (1, 3), (1, 4)] with
  | 0 => do
    let left ← body.shown first
    let right ← body.shown second
    guarded body s!"pushFront {name} := fields({left.text}, {right.text})" []
      (.givenAll [left.meaning, right.meaning] fun row => .update name fun
        | .rows rows => some (.rows (row :: rows))
        | _ => none)
  | 1 =>
    guarded body s!"popFront {name}" [] (.update name fun
      | .rows (_ :: rest) => some (.rows rest)
      | empty => some empty)
  | 2 => do
    let count ← fresh "size"
    amounts body s!"length {name} as {count}" count name
  | 3 => do
    let front ← fresh "front"
    guarded body s!"head {name} as {front}" [(s!"{front}_first", first), (s!"{front}_second",
        second)]
      (.fetch name fun
        | .rows ([left, right] :: _) =>
          .bindAll [(s!"{front}_first", left), (s!"{front}_second", right)]
        | _ => .refuse)
  | _ => guarded body s!"reset {name}" [] (.store name (.rows []))

private def recordStep (body : Body) (name : String) (first second : Ty) : Step := do
  if ← oneIn 2 then
    let left ← body.shown first
    let right ← body.shown second
    return always body s!"write {name} := fields({left.text}, {right.text})" []
      (.givenAll [left.meaning, right.meaning] fun row => .store name (.leaves row))
  let result ← fresh "r"
  guarded body s!"read {name} as {result}" [(s!"{result}_first", first), (s!"{result}_second",
      second)]
    (.fetch name fun
      | .leaves [left, right] =>
        .bindAll [(s!"{result}_first", left), (s!"{result}_second", right)]
      | _ => .lose)

private def stateStep (body : Body) : Step := do
  let usable := body.fields.filter fun item => !body.shared || item.shape.simple
  let some field ← pick (usable.map some) | return ([], body)
  match field.shape with
  | .cell type => cellStep body field.name type
  | .map key value => mapStep body field.name key value
  | .set key => setStep body field.name key
  | .counter => counterStep body field.name
  | .nested outer inner value => nestedStep body field.name outer inner value
  | .sequence first second => listStep body field.name first second
  | .record first second => recordStep body field.name first second

private def bindLocal (body : Body) (name : String) (value : Typed type)
    (kind : Option NamedUInt := none) : Body :=
  {body with
    scope := body.scope.with name type value.secret kind
    act := body.act.after (.given value.meaning (.bind name))}

private def localStep (body : Body) : Step := do
  if let some kind ← (if ← oneIn 3 then pick (body.scope.kinds.map some) else pure none) then
    let value ← namedValue body.scope kind body.fuel
    let name ← fresh "v"
    return ([s!"let {name} := {value.tree.text}"], bindLocal body name value kind)
  let type ← scalarType
  let value ← exact body.scope type body.fuel
  let name ← fresh "v"
  return ([s!"let {name} := {value.tree.text}"], bindLocal body name value)

private def callStep (body : Body) : Step := do
  let some procedure ← pick (body.procedures.map some) | stateStep body
  let mut lines := []
  let mut names := []
  let mut current := body
  for type in procedure.parameters do
    let name ← fresh "v"
    let value ← exact body.scope type body.fuel
    lines := lines ++ [s!"let {name} := {value.published.tree.text}"]
    current := bindLocal (type := type) current name {value with secret := false}
    names := names ++ [name]
  let act : Act := .givenAll (names.map named) procedure.run
  return (lines ++ [s!"{procedure.name}({String.intercalate ", " names})"],
    {current with act := current.act.after act})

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
  | 2 => do
    let claim ← body.claim
    guarded body s!"assert {claim.text}, \"assertion {← below 9}\"" []
      (.branch claim.meaning id .refuse)
  | 3 => do
    let test ← body.test
    let inside := {body with nested := true, act := id}
    let (yes, first) ← statements inside (depth - 1) (← below 3)
    let (no, second) ← statements inside (depth - 1) (← below 3)
    let act := Act.branch test.meaning (.within id first.act) (.within id second.act)
    return ([s!"if {test.text} then \{"] ++ indented yes ++ ["} else {"] ++ indented no ++ ["}"],
      body.next [] act)
  | 4 => do
    let index ← fresh "i"
    let start ← below 3
    let scope := body.scope.with index .native false
    let inside := {body with nested := true, act := id, scope}
    let (lines, after) ← statements inside (depth - 1) (1 + (← below 2))
    let count ← below 3
    let act := (List.range count).foldl (fun act step =>
      Act.after act (.within ((index, .number (start + step)) :: ·) after.act)) (id : Act)
    return ([s!"for {index} in {start} ..< {start + count} do"] ++ indented lines ++ ["end"],
      body.next [] act)
  | _ => callStep body

end

end RandomContracts
