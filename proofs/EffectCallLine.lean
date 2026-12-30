import proofs.EffectCallReason

/-! The lines of `noctium test` about the circuit of each entry. -/
namespace Noctium.EffectCall.Reason

open Lean Verification

/-- Returns whether the circuit file and the ledger plan file match the entry, or why not. -/
def line (contract : Lean.Name) (ctor : Option Constructor) (decls : List StateDecl)
    (call : Entrypoint) (circuit plan : ArtifactBytes.Bytes) : String :=
  let verdict := match compare contract ctor decls call circuit plan with
    | [] => if call.effects.any readsTime then s!"yes, if {premise}" else "yes"
    | [reason] => s!"no. {reason.text}"
    | reason :: more => s!"no. {reason.text} (and {more.length} more)"
  s!"{contract}.{call.name}: circuit compared with contract: {verdict}"
where
  premise := "Midnight gives the block time in Unix seconds at the place that our model assumes"

/-- Reads the manifest that the compiler wrote into a directory. -/
def manifest (directory : String) : IO (List (String × Json)) := do
  let file ← IO.ofExcept (Json.parse (← IO.FS.readFile s!"{directory}/noctium.json"))
  (← IO.ofExcept (Backend.Native.arrayField file "contracts")).toList.mapM fun listed => do
    return (← IO.ofExcept (listed.getObjValAs? String "name"), listed)

/-- Runs an action on each entry with the files that the compiler wrote for it. -/
def eachEntry (directory : String) (contracts : List Contract)
    (action : String → Contract → Entrypoint → ArtifactBytes.Bytes → ArtifactBytes.Bytes → IO Unit) :
    IO Unit := do
  let bytes (item : Json) (key : String) : IO ArtifactBytes.Bytes := do
    let file ← IO.ofExcept (item.getObjValAs? String key)
    return (← IO.FS.readBinFile s!"{directory}/{file}").data.toList
  for ((name, listed), contract) in (← manifest directory).zip contracts do
    let written ← IO.ofExcept (Backend.Native.arrayField listed "entrypoints")
    unless written.size == contract.entrypoints.length do
      throw (IO.userError s!"{name}: the compiler wrote {written.size} entrypoints")
    for (call, item) in contract.entrypoints.zip written.toList do
      let listedName ← IO.ofExcept (item.getObjValAs? String "name")
      unless listedName == call.name do
        throw (IO.userError s!"{name}.{call.name}: the compiler wrote {listedName} in its place")
      action name contract call (← bytes item "nativeCircuitFile") (← bytes item "nativePlanFile")

/-- Prints the line of each entry in a directory of compiled files. -/
def printLines (directory : String) (contracts : List Contract) : IO Unit :=
  eachEntry directory contracts fun name contract call circuit plan =>
    IO.println (line name.toName contract.constructor contract.state call circuit plan)

open Elab Command in
/-- Returns the contracts of a directory of compiled files as a term. -/
def contractsOf (directory : String) : CommandElabM Term := do
  let names := (← manifest directory).toArray.map fun (name, _) => mkCIdent name.toName
  `([$names,*])

open Elab Command in
elab "#compare_circuits " directory:str : command => do
  elabCommand (← `(#eval printLines $directory $(← contractsOf directory.getString)))

end Noctium.EffectCall.Reason
