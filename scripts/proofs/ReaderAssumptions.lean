import Lean

open Lean Meta

private def fileTypes : List Name :=
  [``Lean.Json, ``ByteArray, ``String, `Noctium.Verification.ArtifactBytes.Bytes]

private def holdsFile (type : Expr) : MetaM Bool := do
  let named (type : Expr) := (type.getAppFn.constName?.map fileTypes.contains).getD false
  if named type then return true
  let type ← whnfR type
  if type.isAppOfArity ``List 1 || type.isAppOfArity ``Array 1 then
    return type.appArg!.isConstOf ``UInt8 || type.appArg!.isConstOf ``Lean.Json
  return named type

private def isReader (name : Name) : MetaM Bool := do
  let some (.defnInfo info) := (← getEnv).find? name | return false
  forallTelescope info.type fun arguments result => do
    let kind := (← whnfR result).getAppFn.constName?
    unless kind == some ``Except || kind == some ``Option || kind == some ``Bool do return false
    arguments.anyM fun argument => do holdsFile (← inferType argument)

private def moduleOf (name : Name) : MetaM Name := do
  let env ← getEnv
  let some index := env.getModuleIdxFor? name | return .anonymous
  return env.header.moduleNames[index.toNat]!

private def isLocal (name : Name) : MetaM Bool :=
  return [`Noctium, `proofs, `examples, `tests, `scripts].contains (← moduleOf name).getRoot

private def isProposition (info : ConstantInfo) : MetaM Bool :=
  forallTelescope info.type fun _ result => return result.isProp

private partial def assumed (expression : Expr) (seen found : IO.Ref NameSet) : MetaM Unit := do
  for name in expression.getUsedConstants do
    if (← seen.get).contains name then continue
    seen.modify (·.insert name)
    unless ← isLocal name do continue
    if ← isReader name then found.modify (·.insert name)
    let some info := (← getEnv).find? name | continue
    unless ← isProposition info do continue
    match info with
    | .defnInfo info => assumed info.value seen found
    | .inductInfo info =>
      for constructorName in info.ctors do
        let some constructorInfo := (← getEnv).find? constructorName | continue
        assumed constructorInfo.type seen found
    | _ => pure ()

private partial def reached (pending : List Name) (seen : NameSet) : MetaM NameSet := do
  let name :: rest := pending | return seen
  if seen.contains name then return ← reached rest seen
  let mut next := rest
  if ← isLocal name then
    for version in [name, name ++ `_unsafe_rec] do
      if let some value := ((← getEnv).find? version).bind (·.value?) then
        next := value.getUsedConstants.toList ++ next
  reached next (seen.insert name)

private def printRow (name : Name) (readers : NameSet) : MetaM Unit := do
  let fields := name :: (← moduleOf name) :: readers.toList
  IO.println ("\t".intercalate (fields.map toString))

private def isNamed (words : Std.HashSet String) (name : Name) : Bool :=
  words.contains name.toString ||
    match name with
    | .str _ last => last.contains '_' && words.contains last
    | _ => false

private def printTheorems (words : Std.HashSet String) : MetaM Unit := do
  for (name, info) in (← getEnv).constants.map₁.toList do
    unless info matches .thmInfo _ do continue
    unless isNamed words name && (← isLocal name) do continue
    let seen ← IO.mkRef ({} : NameSet)
    let found ← IO.mkRef ({} : NameSet)
    forallTelescope info.type fun arguments _ => do
      for argument in arguments do
        let type ← inferType argument
        if ← isProp type then assumed type seen found
    printRow name (← found.get)

private def printDriver (driver : Name) : MetaM Unit := do
  let root := if driver == `scripts.proofs.CounterArtifactReaders then `checkCounterArtifacts else `main
  unless (← moduleOf root) == driver do throwError "missing driver entry point {root} in {driver}"
  let mut readers : NameSet := {}
  for name in (← reached [root] {}).toList do
    if (← isLocal name) && (← isReader name) then readers := readers.insert name
  let env ← getEnv
  for name in env.header.moduleNames, data in env.header.moduleData do
    if name == driver then
      let modules := data.imports.toList.map (·.module.toString)
      IO.println ("\t".intercalate ("imports" :: driver.toString :: modules))
  printRow root readers

unsafe def main (arguments : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let run (modules : List String) (action : MetaM Unit) : IO Unit := do
    let imports := modules.map fun name => ({module := name.toName} : Import)
    let env ← importModules imports.toArray {}
    let _ ← action.run'.toIO {fileName := "", fileMap := default, maxHeartbeats := 0} {env}
  match arguments with
  | ["theorems", words, modules] =>
    let words ← IO.FS.lines words
    run (← IO.FS.lines modules).toList (printTheorems (Std.HashSet.ofArray words))
  | "drivers" :: modules => for name in modules do run [name] (printDriver name.toName)
  | _ => throw (IO.userError "expected theorems WORDS MODULES or drivers MODULE...")
