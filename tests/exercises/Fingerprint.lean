import Lean

open Lean

/-- Print what each judge module declares. The modules are loaded without their syntax,
so a submission cannot change this output. The values of filled holes are left out,
because those are the participant's own. -/
def main (args : List String) : IO UInt32 := do
  let [modulesJson, holesJson] := args | throw (IO.userError "expected MODULES HOLES")
  let read (text : String) : IO (Array Name) := do
    let names : Array String ← IO.ofExcept ((Json.parse text).bind fromJson?)
    return names.map String.toName
  let modules ← read modulesJson
  let holes ← read holesJson
  initSearchPath (← findSysroot)
  let env ← importModules (modules.map ({ module := · })) {}
  let mut rows : Array Json := #[]
  for module in modules do
    let some index := env.getModuleIdx? module | throw (IO.userError s!"missing {module}")
    for name in env.header.moduleData[index.toNat]!.constNames do
      let some info := env.find? name | throw (IO.userError s!"missing {name}")
      let shown (e : Lean.Expr) := s!"{e.hash} {e}"
      let value := match info with
        | .defnInfo definition =>
          if holes.contains name then "filled by the participant" else shown definition.value
        | .thmInfo _ => "theorem"
        | _ => "other"
      rows := rows.push (toJson #[name.toString, toString info.levelParams, shown info.type, value])
  IO.println (toJson rows).compress
  return 0
