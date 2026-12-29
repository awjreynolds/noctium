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

private def listing (env : Environment) (file : String) (fileMap : FileMap) (commands : Array Syntax)
    (name : Name) (ep : Entrypoint) : String := Id.run do
  let mut sources := []
  let mut aliases := []
  let mut outputs := []
  for command in commands do
    let circuit := site file fileMap command == ep.circuit.span ||
      (command[1].isIdent && (ep.circuit.name.splitOn ".").getLast? == some command[1].getId.toString)
    for node in command.topDown do
      if node.getNumArgs > 0 && !node.isOfKind `null then
        let span := site file fileMap node
        if circuit && ["let", "private", "public"].contains node[0].getAtomVal && node[1].isIdent then
          aliases := (span.line, node[1].getId.toString) :: aliases
        if circuit && node[0].getAtomVal == "read" && node[1].getAtomVal == "private" then
          aliases := (span.line, node[4].getId.toString) :: aliases
        if circuit && node[0].getAtomVal == "output" then
          outputs := (node[1].getId.toString, span) :: outputs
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
    | some input => (aliases.lookup input.span.line).getD (if n.startsWith "$helper" then "witness input" else n)
    | none => n
  let results := ep.circuit.outputs.map fun out =>
    {out with span := (outputs.lookup out.name).getD out.span}
  let view := PublicView.operation name {ep with circuit.outputs := results} (some env)
  let written := fun (span : SourceSpan) (token : String) =>
    match sites.lookup span with
    | some node => (node.find? fun part => part.getAtomVal == token).isSome
    | none => span.file != file
  let rendered := view.lines.filterMap fun line =>
    if line.label.startsWith "success requires a value from" && !written line.span "cast(" then none
    else if line.label == "success requires the inline assertion" && !written line.span "assert(" then none
    else some <| PublicView.Line.render {line with dependencies := (line.dependencies.map display).eraseDups} source
  return String.intercalate "\n" (s!"{name}.{ep.name}" :: rendered.eraseDups)

private def showEntries (commands : Array Syntax) : CommandElabM Unit := do
  let env ← getEnv
  let some target := selection.getState env | return
  if (← get).messages.hasErrors || (← hasFailedDeclaration) then return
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
    IO.println (listing env (← getFileName) (← getFileMap) declarations name ep)
  IO.println "The contract, entry name and salted call commitment are public. Small inputs to unsalted hashes are guessable."
  IO.println "Scope: successful calls only. Deployment and failed transactions on chain are excluded."
  IO.println "Conditions cover assertions, unsigned subtraction and narrowing casts at their written sites. Generated bounds and other implicit checks are omitted."
  IO.println "Reads include possible earlier writes to the same collection, even at other keys."
  IO.println "This list does not cover what two calls together reveal, what the person making the proof sees, or time and sender."

initialize addModuleLinter {run := showEntries}

end Noctium.PublicCheck
