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
    (name : Name) (state : List StateDecl) (ep : Entrypoint) : String := Id.run do
  let mut sources := []
  let mut aliases := []
  let mut returns := []
  for command in commands do
    if command.isOfKind ``Noctium.sourceFunctionCommand then
      if let some token := command.getArgs.find? (·.isToken "return") then
        let span := site file fileMap token
        let expression := command[command.getNumArgs - 2]
        returns := (site file fileMap command, (span, "return " ++ snippet fileMap expression)) :: returns
    for node in command.topDown do
      if node.getNumArgs > 0 && !node.isOfKind `null then
        let span := site file fileMap node
        if ["let", "private", "public"].contains node[0].getAtomVal && node[1].isIdent then
          aliases := (span, node[1].getId.toString) :: aliases
        if node[0].getAtomVal == "read" && node[1].getAtomVal == "private" then
          aliases := (span, node[4].getId.toString) :: aliases
        if node[0].getAtomVal != "entry" && !(node[0].getAtomVal.startsWith "noctium_") then
          sources := (span, node) :: sources
  let sites := sources.reverse
  let source := fun (span : SourceSpan) =>
    if span.file != file then "(source outside this file)"
    else if span == ep.span then s!"entry {ep.name}"
    else if let some result := returns.find? (·.2.1 == span) then result.2.2
    else match sites.lookup span with
      | some node => snippet fileMap node
      | none => ((fileMap.source.splitOn "\n")[span.line - 1]?.getD "").trimAscii.toString
  let display := fun (n : String) =>
    if n.startsWith "noctium_opening_" then "fresh opening"
    else if n.startsWith "noctium_result_" then "reply of the call"
    else match ep.circuit.inputs.find? (·.name == n) with
      | some input => (aliases.lookup input.span).getD n
      | none => n
  let view := PublicView.operation name ep (some env) (some state)
  let mut groups : Array (SourceSpan × List PublicView.Line) := #[]
  let mut fallback := []
  for line in view.lines do
    let deps := (line.dependencies.map display).eraseDups
    if line.label == "condition not located" then
      fallback := deps
    else
      let span := ((returns.lookup line.span).map Prod.fst).getD line.span
      let item := {line with span, dependencies := deps}
      match groups.findIdx? (·.1 == span) with
      | none => groups := groups.push (span, [item])
      | some i => groups := groups.modify i fun (key, items) => (key, items ++ [item])
  let rendered := groups.toList.map fun (span, items) =>
    let details := items.map fun item =>
      let title := if item.description.isEmpty then item.label else item.description
      let suffix := if item.dependencies.isEmpty then "" else
        "  depends on private: " ++ String.intercalate ", " item.dependencies
      (title, suffix)
    let unique := details.eraseDups
    let first := unique.headD ("", "")
    let more := (unique.drop 1).map fun (title, suffix) => " | " ++ title ++ suffix
    s!"{span.file}:{span.line}:{span.column}  {first.1}  {source span}" ++ first.2 ++ String.join more
  let extra := fallback.map fun n => s!"also depends on private: {n} (condition not located)"
  return String.intercalate "\n" (s!"{name}.{ep.name}" :: rendered ++ extra)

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
          entries := entries.push (name, contract.state, ep)
  if entries.isEmpty then throwError "no matching public entry '{target}'"
  if !target.isEmpty && entries.size > 1 then
    throwError "ambiguous entry '{target}', use the qualified name"
  for (name, state, ep) in entries do
    IO.println (listing env (← getFileName) (← getFileMap) declarations name state ep)
  IO.println "The contract, entry name and salted call commitment are public. Small inputs to unsalted hashes are guessable."
  IO.println "Scope: successful calls only. Deployment and failed transactions on chain are excluded."
  IO.println "Depends on means computed from it, not readable."
  IO.println "Not listed: success also shows that a private index was in range, an inverted value was not 0 and a decoded value was well formed."
  IO.println "Reads include possible earlier writes to the same collection, even at other keys."
  IO.println "This list does not cover what two calls together reveal, what the person making the proof sees, or time and sender."

initialize addModuleLinter {run := showEntries}

end Noctium.PublicCheck
