import tests.RandomContracts.Statement

namespace RandomContracts
open Noctium (Ty)

structure FixedCell where
  name : String
  constant : Option Nat

structure Promise where
  fixed : List FixedCell := []
  entry : String := ""
  steps : List Known := []
  required : List Known := []
  outputs : List (String × Known) := []
  start : Environment → Environment := id
  act : Act := id
  returns : List (String × Known) := []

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
  let header := s!"noctium_function helper({String.intercalate ",
      " parameters}) : {typeText result} where"
  let meaning := fun given => value.meaning (names.zip given)
  return ({name := "helper", parameters := types, result, meaning},
    [header, s!"  return {value.tree.text}", "end", ""])

private def inputs (kinds : List NamedUInt) : Gen (List Variable) := do
  let count := 1 + (← below 4)
  (List.range count).mapM fun index => do
    let kind ← if ← oneIn 2 then pick (kinds.map some) else pure none
    let type ← match kind with
      | some kind => pure (.uint kind.maximum)
      | none => scalarType
    return {name := s!"a{index}", type, secret := ← oneIn 3, kind}

private structure Arguments where
  lines : Lines
  scope : Scope
  promise : Promise

private structure Arm where
  lines : Lines := []
  meaning : Known := fun _ => .number 1

private def arm (scope : Scope) : Gen Arm := do
  match ← below 3 with
  | 0 => return {}
  | 1 => do
    let type ← scalarType
    let value ← exact scope type 1
    let bound ← fresh "v"
    return ⟨[s!"  let {bound} := {value.tree.text}"], scope.meaning value⟩
  | _ => do
    let claim ← exact scope .bool 1
    let meaning := scope.meaning claim
    return ⟨[s!"  assert {claim.published.tree.text}, \"arm refused\""], fun names =>
      (meaning names).onNumber fun held => if held == 1 then .number 1 else .fails⟩

private def branches (scope : Scope) : Gen Arm := do
  let test ← exact scope .bool 1
  let yes ← arm scope
  let no ← arm scope
  let otherwise := if no.lines.isEmpty then [] else "else" :: no.lines
  return ⟨[s!"if {test.published.tree.text} then"] ++ yes.lines ++ otherwise ++ ["end"],
    fun names => (scope.meaning test names).either (yes.meaning names) (no.meaning names)⟩

private def arguments (name : String) (functions : List Function) (kinds : List NamedUInt) :
    Gen Arguments := do
  let values ← inputs kinds
  let readable ← if functions.isEmpty then oneIn 3 else pure true
  let mut scope : Scope := {variables := values, functions, kinds, readable}
  let mut lines := values.map fun item =>
    s!"{if item.secret then "private" else "public"} {item.name} : {item.typeText}"
  let mut promise : Promise := {}
  for _ in [0:← below 3] do
    let bound ← fresh "v"
    if let some kind ← (if ← oneIn 3 then pick (kinds.map some) else pure none) then
      let value ← namedValue scope kind 2
      lines := lines ++ [s!"let {bound} : {kind.name} := {value.tree.text}"]
      promise := {promise with steps := scope.meaning value :: promise.steps}
      scope := scope.bind bound value kind
      continue
    let type ← scalarType
    let value ← exact scope type 2
    lines := lines ++ [s!"let {bound} : {typeText type} := {value.tree.text}"]
    promise := {promise with steps := scope.meaning value :: promise.steps}
    scope := scope.bind bound value
  if readable && (← oneIn 2) then
    let both ← branches scope
    lines := lines ++ both.lines
    promise := {promise with steps := both.meaning :: promise.steps}
  if ← oneIn 3 then
    let condition ← exact scope .bool 2
    lines := lines ++ [s!"assert {condition.tree.text}, \"input refused\""]
    promise := {promise with required := [scope.meaning condition]}
  let mut results := []
  for index in List.range (← below 3) do
    let type ← scalarType
    let value ← exact scope type 2
    let bound := s!"o{index}"
    lines := lines ++ [s!"output {bound} : {typeText type} := {value.published.tree.text}"]
    results := {name := bound, type} :: results
    promise := {promise with outputs := (bound, scope.meaning value) :: promise.outputs}
  let outputs := promise.outputs
  let start := fun (inputs : Environment) =>
    outputs.map (fun (name, meaning) => (name, meaning inputs)) ++ inputs
  let keyword := if readable then "noctium_witness_circuit" else "noctium_circuit"
  let libraries := if functions.isEmpty then "" else
    s!" with {String.intercalate ", " (functions.map (·.name))}"
  return {lines := [s!"{keyword} {name}{libraries} where"] ++ indent 1 lines ++ ["end", ""]
          scope := {variables := results ++ values, kinds}
          promise := {promise with start}}

private def eventValue (scope : Scope) (field : Noctium.EventFieldType) : Gen String := do
  if let .bytes 256 := field then
    let half := exact scope (.bytes 128) 0
    return ((← half).concat (← half)).published.tree.text
  let type := match field with
    | .bytes length => Ty.bytes length
    | .flag => .bool
    | .amount => .uint (2 ^ 128 - 1)
  return (← exact scope type 0).published.tree.text

private def emission (scope : Scope) : Gen String := do
  let (name, kind) : String × Noctium.EventKind ← match ← below 4 with
    | 0 | 1 => pure ("ShieldedSpend", .shieldedSpend)
    | 2 => pure ("Misc", .misc)
    | _ => pure ("ShieldedBurn", .shieldedBurn)
  let fields ← kind.fields.mapM fun (key, field) =>
    return s!"{key} := {← eventValue scope field}"
  let guardText ← if ← oneIn 3 then do
      pure s!"when {← eventValue scope .flag} "
    else pure ""
  return s!"{guardText}emitEvent({name}, {String.intercalate ", " fields})"

private def fixedCells : Gen (List FixedCell) := do
  if !(← oneIn 2) then return []
  (List.range (1 + (← below 2))).mapM fun index => do
    let constant ← if ← oneIn 2 then pure (some (1 + (← below 255))) else pure none
    return {name := s!"fixed{index}", constant}

private def fixedState (cells : List FixedCell) : Lines :=
  if cells.isEmpty then [] else
    let parameters := cells.filterMap fun cell =>
      if cell.constant.isSome then none else some s!"init_{cell.name} : Native"
    let lines := cells.map fun cell =>
      let value := (cell.constant.map toString).getD s!"init_{cell.name}"
      s!"  initialize {cell.name} := {value}"
    cells.map (fun cell => s!"sealed cell {cell.name} : Native") ++
      [s!"constructor({String.intercalate ", " parameters}) where"] ++ lines ++ ["end"]

private def entryText (name circuit : String) (item : Arguments) (fields : List Field)
    (procedures : List Procedure) : Gen (List FixedCell → Gen (Lines × Promise)) := do
  let (lines, body) ← statements {scope := item.scope, fields, procedures} 2 (1 + (← below 5))
  let mut returns := []
  let mut results := []
  for index in List.range (← below 3) do
    let type ← scalarType
    let value ← assignable body.scope type 1
    results := results ++ [s!"return out{index} : {typeText type} := {value.published.tree.text}"]
    returns := (s!"out{index}", value.meaning) :: returns
  let events ← variation do
    if ← oneIn 2 then several (1 + (← below 2)) (emission body.scope) else pure []
  return fun fixed => do
    let mut reads := []
    let mut extra := []
    let mut act := body.act
    let mut outputs := returns
    for cell in fixed do
      let localName := s!"seen_{cell.name}"
      let result := s!"out_{cell.name}"
      let check ← oneIn 2
      let bump ← oneIn 2
      reads := reads ++ [s!"read {cell.name} as {localName}"]
      if check then
        reads := reads ++ [s!"assert {localName} != 0, \"zero cell\""]
      act := act.after (.fetch cell.name fun held =>
        if check && held.number == 0 then .refuse else .bind localName (.number held.number))
      let value := if bump then s!"add({localName}, 1)" else localName
      extra := extra ++ [s!"return {result} : Native := {value}"]
      outputs := (result, fun names =>
        let seen := (names.lookup localName).getD .unknown
        if bump then seen.onNumber fun n => .inField (n + 1) else seen) :: outputs
    let steps := lines ++ events ++ reads ++ results ++ extra
    return ([s!"entry {name} uses {circuit} where"] ++ indent 1 steps ++ ["end"],
      {item.promise with entry := name, act, returns := outputs, fixed})

private def procedureText (fields : List Field) : Gen (Procedure × Lines) := do
  let types ← several (1 + (← below 2)) scalarType
  let names ← types.mapM fun _ => fresh "x"
  let scope : Scope :=
    {variables := (names.zip types).map fun (name, type) => {name, type}}
  let (lines, body) ← statements {scope, fields, fuel := 1, shared := true} 1 (1 + (← below 2))
  let run := fun given => Act.within (fun _ => names.zip given) body.act
  let parameters := (names.zip types).map fun (name, type) => s!"{name} : {typeText type}"
  return ({name := "shared", parameters := types, run},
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

def contract : Gen (String × List Promise) := do
  let functions ← if ← oneIn 4 then some <$> functionText else pure none
  let functions := functions.toList
  let fields ← (List.range (1 + (← below 4))).mapM field
  let entries := List.range (1 + (← below 2))
  let kinds ← namedTypes
  let argumentSets ← entries.mapM fun index =>
    arguments s!"Inputs{index}" (functions.map (·.1)) kinds
  let procedures ← if ← oneIn 4 then some <$> procedureText fields else pure none
  let procedures := procedures.toList
  let bodies ← (argumentSets.zip entries).mapM fun (item, index) =>
    entryText s!"e{index}" s!"Inputs{index}" item fields (procedures.map (·.1))
  let records := fields.any fun item => item.shape matches .record ..
  let constructed ← if !records && (← oneIn 3) then constructorText fields else pure []
  let fixed ← if !records && constructed.isEmpty then variation fixedCells else pure []
  let bodies ← variation (bodies.mapM (· fixed))
  let lines := kinds.map (·.text) ++ functions.flatMap (·.2) ++ argumentSets.flatMap (·.lines) ++
    ["noctium_contract Subject where"] ++
    indent 1 (fields.map Field.text ++ constructed ++ fixedState fixed ++
      procedures.flatMap (·.2) ++ bodies.flatMap (·.1)) ++
    ["end"]
  return (String.intercalate "\n" lines ++ "\n", bodies.map (·.2))

end RandomContracts
