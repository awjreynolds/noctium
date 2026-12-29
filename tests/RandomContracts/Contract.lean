import tests.RandomContracts.Statement

namespace RandomContracts
open Noctium (Ty)

private def indent (depth : Nat) (lines : Lines) : Lines :=
  lines.map ("".pushn ' ' (2 * depth) ++ ·)

private def functionText : Gen (Function × Lines) := do
  let types ← several (1 + (← below 2)) scalarType
  let result ← scalarType
  let names ← types.mapM fun _ => fresh "x"
  let scope : Scope := {
    variables := (names.zip types).map fun (name, type) => {name, type, secret := true}
    readable := true}
  let value ← exact scope result 1
  let parameters := (names.zip types).map fun (name, type) => s!"{name} : {typeText type}"
  let header := s!"noctium_function helper({String.intercalate ", " parameters}) : {typeText result} where"
  return ({name := "helper", parameters := types, result},
    [header, s!"  return {value.tree.text}", "end", ""])

private def inputs : Gen (List Variable) := do
  let count := 1 + (← below 4)
  (List.range count).mapM fun index =>
    return {name := s!"a{index}", type := ← scalarType, secret := ← oneIn 3}

private structure Arguments where
  lines : Lines
  scope : Scope

private def arguments (name : String) (functions : List Function) : Gen Arguments := do
  let values ← inputs
  let readable ← if functions.isEmpty then oneIn 3 else pure true
  let mut scope : Scope := {variables := values, functions, readable}
  let mut lines := values.map fun item =>
    s!"{if item.secret then "private" else "public"} {item.name} : {typeText item.type}"
  for _ in [0:← below 3] do
    let type ← scalarType
    let value ← exact scope type 2
    let bound ← fresh "v"
    lines := lines ++ [s!"let {bound} : {typeText type} := {value.tree.text}"]
    scope := scope.with bound type value.secret
  if ← oneIn 3 then
    lines := lines ++ [s!"assert {(← exact scope .bool 2).tree.text}, \"input refused\""]
  let mut results := []
  for index in List.range (← below 3) do
    let type ← scalarType
    let value ← exact scope type 2
    let bound := s!"o{index}"
    lines := lines ++ [s!"output {bound} : {typeText type} := {value.published.tree.text}"]
    results := {name := bound, type} :: results
  let keyword := if readable then "noctium_witness_circuit" else "noctium_circuit"
  let libraries := if functions.isEmpty then "" else
    s!" with {String.intercalate ", " (functions.map (·.name))}"
  return {lines := [s!"{keyword} {name}{libraries} where"] ++ indent 1 lines ++ ["end", ""]
          scope := {variables := results ++ values}}

private def entryText (name circuit : String) (scope : Scope) (fields : List Field)
    (procedures : List Procedure) : Gen Lines := do
  let (lines, body) ← statements {scope, fields, procedures} 2 (1 + (← below 5))
  let mut results := []
  for index in List.range (← below 3) do
    let type ← scalarType
    let value ← assignable body.scope type 1
    results := results ++ [s!"return out{index} : {typeText type} := {value.published.tree.text}"]
  return [s!"entry {name} uses {circuit} where"] ++ indent 1 (lines ++ results) ++ ["end"]

private def procedureText (fields : List Field) : Gen (Procedure × Lines) := do
  let types ← several (1 + (← below 2)) scalarType
  let names ← types.mapM fun _ => fresh "x"
  let scope : Scope :=
    {variables := (names.zip types).map fun (name, type) => {name, type}}
  let (lines, _) ← statements {scope, fields, fuel := 1, shared := true} 1 (1 + (← below 2))
  let parameters := (names.zip types).map fun (name, type) => s!"{name} : {typeText type}"
  return ({name := "shared", parameters := types},
    [s!"noctium_function shared({String.intercalate ", " parameters}) : Unit where"] ++
      indent 1 lines ++ ["end"])

private def constructorText (fields : List Field) : Gen Lines := do
  let cells := fields.filterMap fun item => match item.shape with
    | .cell type => some (item.name, type)
    | _ => none
  let parameters := cells.zipIdx.map fun ((_, type), index) => s!"p{index} : {typeText type}"
  let lines := cells.zipIdx.map fun ((name, _), index) => s!"initialize {name} := p{index}"
  let counters := fields.filterMap fun item => match item.shape with
    | .counter => some item.name
    | _ => none
  let steps ← counters.mapM fun name => return s!"increment {name} by {← below 65536}"
  if lines.isEmpty && steps.isEmpty then return []
  return [s!"constructor({String.intercalate ", " parameters}) where"] ++
    indent 1 (lines ++ steps) ++ ["end"]

def contract : Gen String := do
  let functions ← if ← oneIn 4 then some <$> functionText else pure none
  let functions := functions.toList
  let fields ← (List.range (1 + (← below 4))).mapM field
  let entries := List.range (1 + (← below 2))
  let argumentSets ← entries.mapM fun index => arguments s!"Inputs{index}" (functions.map (·.1))
  let procedures ← if ← oneIn 4 then some <$> procedureText fields else pure none
  let procedures := procedures.toList
  let bodies ← (argumentSets.zip entries).mapM fun (item, index) =>
    entryText s!"e{index}" s!"Inputs{index}" item.scope fields (procedures.map (·.1))
  let records := fields.any fun item => item.shape matches .record ..
  let constructed ← if !records && (← oneIn 3) then constructorText fields else pure []
  let lines := functions.flatMap (·.2) ++ argumentSets.flatMap (·.lines) ++
    ["noctium_contract Subject where"] ++
    indent 1 (fields.map Field.text ++ constructed ++ procedures.flatMap (·.2) ++ bodies.flatten) ++
    ["end"]
  return String.intercalate "\n" lines ++ "\n"

end RandomContracts
