import Noctium.Frontend
import proofs.EffectCallReason

/-! One check that the source, the circuit files and the ledger plans are of the same build. -/
namespace Noctium.EffectCall.Reason

open Lean Verification

/-- A contract or a migration that the source declares. -/
structure Declared where
  name : Lean.Name
  contract : Contract
  migration : _root_.Bool := Bool.false

/-- What the source declares, with the input views of each circuit as JSON text. -/
structure Declarations where
  contracts : List Declared
  circuits : List (String × String)

/-- The files of one entry, and what its ledger plan says about the circuit of the source. -/
structure Built where
  declared : Declared
  call : Entrypoint
  circuit : ArtifactBytes.Bytes
  plan : ArtifactBytes.Bytes
  fields : List (String × Json)

/-- Returns the name of a contract and its entry. -/
def Declared.entry (declared : Declared) (call : Entrypoint) : String :=
  s!"{declared.name}.{call.name}"

abbrev Checked := ExceptT String IO

private def text (row : Json) (key : String) : Checked String :=
  match row.getObjValAs? String key with
  | .ok value => pure value
  | .error _ => throw s!"noctium.json has a row without {key}"

private def rows (file : Json) (key : String) : Checked (List Json) :=
  match file.getObjValAs? (Array Json) key with
  | .ok found => pure found.toList
  | .error _ => throw s!"noctium.json has no list of {key}"

/-- Refuses a list that differs from the names of the source, or that has a name twice. -/
def sameNames (what : String) (source listed : List String) : Except String Unit := do
  for name in source do
    match listed.count name with
    | 0 => throw s!"noctium.json does not list the {what} {name}"
    | 1 => pure ()
    | n + 2 => throw s!"noctium.json lists the {what} {name} {n + 2} times"
  for name in listed do
    unless source.contains name do
      throw s!"noctium.json lists the {what} {name}, and the source does not have it"

private def bytesOf (directory file : String) : Checked ByteArray := do
  unless ← System.FilePath.pathExists s!"{directory}/{file}" do throw s!"the file {file} is absent"
  IO.FS.readBinFile s!"{directory}/{file}"

/-- Returns the bytes of a file with the name of the compiler and the digest of this build. -/
def builtFile (directory : String) (artifacts : List String) (row : Json)
    (key digest file : String) : Checked ArtifactBytes.Bytes := do
  let listed ← text row key
  unless listed == file do throw s!"noctium.json names {listed} in the place of {file}"
  unless artifacts.contains file do throw s!"noctium.json does not list the file {file}"
  let bytes ← bytesOf directory file
  unless EntryPointHash.sha256Hex bytes == (← text row digest) do
    throw s!"the file {file} is not the file of this build, its SHA-256 differs from noctium.json"
  return bytes.data.toList

/-- Returns the fields that the compiler adds to the circuit in a ledger plan of this build. -/
def circuitFields (source : Declarations) (artifacts : List String) (standalone : List Json)
    (owner : Lean.Name) (call : Entrypoint) : Checked (List (String × Json)) := do
  let own := (moduleCircuitDeclName owner call.circuit.name).toString
  let name := if source.circuits.any (·.1 == own) then own else call.circuit.name
  let views ← match source.circuits.find? (·.1 == name) with
    | some (_, "") | none => pure []
    | some (_, views) => match Json.parse views with
      | .ok views => pure [("inputViews", views)]
      | .error _ => throw s!"the input views of {name} are not readable"
  let some row := standalone.find? fun row => (row.getObjValAs? String "name").toOption == some name
    | return views
  let file ← text row "file"
  unless file == name ++ ".zkir" do throw s!"noctium.json names {file} in the place of {name}.zkir"
  unless artifacts.contains file do throw s!"noctium.json does not list the file {file}"
  return ("file", toJson file) :: views

/-- Returns the files of every entry of the source, or why they are not of this build. -/
def sameBuild (directory : String) (source : Declarations) : Checked (List Built) := do
  let manifest := String.fromUTF8? (← bytesOf directory "noctium.json")
  let .ok file := Json.parse (manifest.getD "") | throw "noctium.json is not readable"
  let artifacts ← (← rows file "artifacts").mapM (text · "file")
  sameNames "file" artifacts.eraseDups artifacts
  for artifact in artifacts do let _ ← bytesOf directory artifact
  let listed ← (← rows file "contracts").mapM fun row => return (← text row "name", row)
  sameNames "contract" (source.contracts.map (·.name.toString)) (listed.map (·.1))
  let standalone ← rows file "circuits"
  let mut built := []
  for declared in source.contracts do
    let calls := declared.contract.entrypoints
    let entries ← rows ((listed.lookup declared.name.toString).getD .null) "entrypoints"
    let named ← entries.mapM fun row => return (s!"{declared.name}.{← text row "name"}", row)
    sameNames "entry" (calls.map declared.entry) (named.map (·.1))
    for call in calls do
      let row := (named.lookup (declared.entry call)).getD .null
      let circuit ← builtFile directory artifacts row "nativeCircuitFile" "nativeCircuitSha256"
        (Compiler.nativeCircuitFile declared.name call)
      let plan ← builtFile directory artifacts row "nativePlanFile" "nativePlanSha256"
        (Compiler.nativePlanFile declared.name call)
      let fields ← circuitFields source artifacts standalone declared.name call
      built := ⟨declared, call, circuit, plan, fields⟩ :: built
  return built.reverse

/-- Names the imported module that has the source of the compiled files. -/
syntax inModule := " in " ident

open Elab Command in
/-- Returns the contracts and migrations of this file, or of an imported module, as a term. -/
def declarations (part : Option (TSyntax ``inModule)) : CommandElabM Term := do
  let env ← getEnv
  let here ← match part with
    | none => pure fun name => !env.isImportedConst name
    | some part =>
      let module := part.raw[1].getId
      let some index := env.getModuleIdx? module | throwError "the module {module} is not imported"
      pure fun name => env.getModuleIdxFor? name == some index
  let contracts ← ((contractRegistry.getState env).filter here).mapM fun name =>
    `(({name := $(quote name), contract := $(mkCIdent name)} : Declared))
  let migrations ← ((migrationRegistry.getState env).filter here).mapM fun name =>
    let value := mkCIdent name
    `(({name := $(quote name), migration := Bool.true
        contract := {name := Migration.name $value, state := Migration.nextState $value
                     entrypoints := [Migration.entrypoint $value]}} : Declared))
  if (contracts ++ migrations).isEmpty then throwError "the source declares no contract"
  let circuits := (circuitRegistry.getState env).toList.map fun info =>
    let hosted := here info.declName &&
      (witnessRegistry.getState env).any (·.declaration == info.declName)
    let views := if hosted || info.aggregateInputs.isEmpty then ""
      else (Compiler.inputViewsJson info.aggregateInputs).compress
    (info.declName.toString, views)
  `(({contracts := [$(contracts ++ migrations),*], circuits := $(quote circuits)} : Declarations))

end Noctium.EffectCall.Reason
