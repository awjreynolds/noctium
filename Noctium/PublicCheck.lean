import Noctium.Compiler
import Noctium.PublicView

namespace Noctium.PublicCheck
open Lean Elab Command

private initialize selection : EnvExtension (Option String) ←
  registerEnvExtension (pure none)

elab "#noctium_public" selected:str : command => do
  modifyEnv fun env => selection.setState env (some selected.getString)

private def site (file : String) (fileMap : FileMap) (stx : Syntax) : SourceSpan :=
  let pos := fileMap.toPosition (stx.getPos?.getD 0)
  ⟨file, pos.line, pos.column + 1⟩

private def snippet (fileMap : FileMap) (stx : Syntax) : String := Id.run do
  let some range := stx.getRange? | return ""
  let text := String.Pos.Raw.extract fileMap.source range.start range.stop
  return String.intercalate " " ((text.splitOn "\n").map (·.trimAscii.toString))

private def listing (file : String) (fileMap : FileMap) (commands : Array Syntax)
    (name : Name) (ep : Entrypoint) : String := Id.run do
  let mut sources := []
  let mut assertions := #[]
  let mut aliases := []
  let mut outputs := []
  for command in commands do
    let circuit := site file fileMap command == ep.circuit.span ||
      (command[1].isIdent && (ep.circuit.name.splitOn ".").getLast? == some command[1].getId.toString)
    for node in command.topDown do
      if node.getNumArgs > 0 && !node.isOfKind `null then
        let span := site file fileMap node
        if circuit && node[0].getAtomVal == "let" && node[1].isIdent then
          aliases := (span.line, node[1].getId.toString) :: aliases
        if circuit && node[0].getAtomVal == "read" && node[1].getAtomVal == "private" then
          aliases := (span.line, node[4].getId.toString) :: aliases
        if circuit && node[0].getAtomVal == "output" then
          outputs := (node[1].getId.toString, span) :: outputs
        if circuit && node[0].getAtomVal == "assert" then
          assertions := assertions.push span
        if node[0].getAtomVal != "entry" && !(node[0].getAtomVal.startsWith "noctium_") then
          sources := (span, node) :: sources
  let sites := sources.reverse
  let source := fun (span : SourceSpan) =>
    if span.file != file then "(source outside this file)"
    else if span == ep.span then s!"entry {ep.name}"
    else match sites.lookup span with
      | some node => snippet fileMap node
      | none => ((fileMap.source.splitOn "\n")[span.line - 1]?.getD "").trimAscii.toString
  let display := fun (n : String) =>
    match ep.circuit.inputs.find? (·.name == n) with
    | some input => if n.startsWith "$helper" then (aliases.lookup input.span.line).getD n else n
    | none => n
  let results := ep.circuit.outputs.map fun out =>
    {out with span := (outputs.lookup out.name).getD out.span}
  let view := PublicView.operation name {ep with circuit.outputs := results} assertions.toList
  return String.intercalate "\n" (s!"{name}.{ep.name}" :: view.lines.map fun line =>
    PublicView.Line.render {line with dependencies := line.dependencies.map display} source)

private def showEntries (commands : Array Syntax) : CommandElabM Unit := do
  let env ← getEnv
  let some target := selection.getState env | return
  let declarations := commands.filter fun cmd => cmd[0].getAtomVal.startsWith "noctium_"
  let mut entries := #[]
  for name in contractRegistry.getState env do
    unless env.isImportedConst name do
      let contract ← unsafe Evaluation.evalComplete Contract ``Contract name
      for ep in contract.entrypoints do
        if target.isEmpty || target == ep.name || target == s!"{name}.{ep.name}" then
          entries := entries.push (name, ep)
  if entries.isEmpty then throwError "no matching public entry '{target}'"
  if !target.isEmpty && entries.size > 1 then
    throwError "ambiguous entry '{target}', use the qualified name"
  for (name, ep) in entries do
    IO.println (listing (← getFileName) (← getFileMap) declarations name ep)
  IO.println "This list does not cover what two calls together reveal, what the person making the proof sees, or time and sender."

initialize addModuleLinter {run := showEntries}

end Noctium.PublicCheck
