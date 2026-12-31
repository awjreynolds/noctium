import Noctium.PublicView
import Noctium.Compiler
import Noctium.Testing.Wallet
import Noctium.Verification

namespace Noctium
open Lean Verification

open scoped Noctium

private def location (s : SourceSpan) : Json :=
  Json.mkObj [("file", toJson s.file), ("line", toJson s.line), ("column", toJson s.column)]

private def constructorRules (env : Environment) (project : String) : IO Json := do
  let file := project ++ "/Contract.lean"
  let input := Parser.mkInputContext (← IO.FS.readFile file) file
  let (_, start, header) ← Parser.parseHeader input
  let mut incomplete := header.hasErrors
  let mut parser := start
  let mut rows := #[]
  repeat
    let (cmd, next, log) := Parser.parseCommand input {env, options := {}} parser {}
    incomplete := incomplete || log.hasErrors
    if Parser.isTerminalCommand cmd then break
    parser := next
    let cmd := withoutDocumentation cmd
    let `(noctium_contract $_:ident where $states:nlstate* $_:nlentry* end) := cmd | continue
    let owner := input.fileMap.toPosition (cmd.getPos?.getD 0)
    for state in states do
      let `(nlstate| constructor($_:nlconstructorparam,*) where $_:nlconstructorinit* end) := state | continue
      for node in state.raw.topDown do
        let some msg := (match node with
          | `(nlconstructorinit| assert $_:nlexpr, $m:str)
          | `(nleffect| assert $_:nlexpr, $m:str)
          | `(nlexpr| assert($_:nlexpr, $m:str, $_:nlexpr)) => some m.getString
          | _ => none) | continue
        let pos := input.fileMap.toPosition (node.getPos?.getD 0)
        rows := rows.push (Json.mkObj [("owner", toJson owner.line), ("ownerColumn", toJson (owner.column + 1)),
          ("message", toJson msg),
          ("span", location ⟨file, pos.line, pos.column + 1⟩)])
  return Json.mkObj [("rules", .arr rows), ("incomplete", toJson incomplete)]

run_cmd do
  if let some project ← IO.getEnv "NOCTIUM_REPORT_PROJECT" then
    IO.println (toJson (← constructorRules (← getEnv) project)).compress

private def entriesOf [Inhabited σ] (ext : SimplePersistentEnvExtension α σ) (env : Environment) : Array α :=
  (Array.range env.header.moduleNames.size).flatMap fun index => ext.getModuleEntries env index

private unsafe def namedRules (env : Environment) (decl : Name) (rows : List Json) : CoreM (List Json) := do
  let some info := (entriesOf witnessRegistry env).find? (·.declaration == decl)
    | let sites := (((entriesOf ruleSites env).find? (·.1 == decl)).map Prod.snd).getD []
      return sites.map fun (_, _, file, line, column) => location ⟨file, line, column⟩
  let program ← Evaluation.evalComplete Helpers.Program ``Helpers.Program info.sourceName
  let steps := (Testing.Wallet.schedule program info.exportName).toOption.getD []
  let messages := steps.filterMap fun
    | .check _ message => some message
    | .request .. => none
  return rows.filterMap fun row => do
    guard (messages.contains (← (row.getObjValAs? String "message").toOption))
    (row.getObjVal? "span").toOption

private unsafe def entrySites (env : Environment) (name : Name) (ep : Entrypoint) : CoreM Json := do
  let own := moduleCircuitDeclName name ep.circuit.name
  let decl := if (entriesOf circuitRegistry env).any (·.declName == own) then own else ep.circuit.name.toName
  let messages := fun target op =>
    ((entriesOf assertionRegistry env |>.find? fun row => row.1 == target && row.2.1 == op).map (·.2.2)).getD []
  let mut circuit := messages decl none
  if let some info := (entriesOf witnessRegistry env).find? (·.declaration == decl) then
    if let some text := info.observationArtifact? then
      if let .ok observation := Json.parse text then
        if let .ok rows := observation.getObjValAs? (List Json) "assertionDiagnostics" then
          circuit := rows ++ circuit
  let guards := ep.effects.zipIdx.filterMap fun (effect, i) =>
    match effect with
    | .require .. | .requireAbsent .. => some (location (ep.effectSpans[i]?.getD ep.span))
    | _ => none
  return Json.mkObj [("circuit", toJson circuit), ("named", toJson (← namedRules env decl circuit)), ("entry", toJson (messages name (some ep.name))),
    ("guards", toJson guards), ("declaration", location ep.circuit.span), ("operation", location ep.span)]

private structure Facts where
  module : Name
  env : Environment
  registered : Array (Name × Audit.Registration)

private def registrations (env : Environment) : Except String (Array (Name × Audit.Registration)) := do
  let mut found := #[]
  for name in entriesOf contractRegistry env do
    for r in entriesOf proofRegistry env do
      let subject := mkApp (mkConst ``AuditPolicy.subject) (mkConst r.policy)
      let target := mkApp (mkConst ``Subject.contract) subject
      if let .ok Bool.true := Kernel.isDefEq env {} target (mkConst name) then
        unless (Audit.check env r.policy r.proof r.role).isOk do throw "invalid proof registration"
        found := found.push (name, r)
  return found

private def inModule (env : Environment) (act : CoreM α) : IO α :=
  Prod.fst <$> act.toIO {fileName := "", fileMap := default, maxHeartbeats := 0} {env}

private def escapeTokenLines : Format → Format
  | .text s => .text (s.replace "\n" "\\u{a}")
  | .nest i f => .nest i (escapeTokenLines f)
  | .append a b => .append (escapeTokenLines a) (escapeTokenLines b)
  | .group f mode => .group (escapeTokenLines f) mode
  | .tag t f => .tag t (escapeTokenLines f)
  | f => f

private def statement (info : ConstantInfo) : CoreM String := Meta.MetaM.run' do
  withOptions (fun opts => pp.maxSteps.set (pp.all.set opts Bool.true) 1000000) do
    let term ← PrettyPrinter.delab info.type
    for node in term.raw.topDown do
      if node.isOfKind ``Lean.Parser.Term.omission then
        throwError "incomplete statement for {info.name}"
    return (escapeTokenLines (← PrettyPrinter.ppTerm term)).pretty 100

private def theorems (env : Environment) (module : Name) : CoreM Json := do
  let some index := env.getModuleIdx? module | throwError "missing module {module}"
  let mut rows := #[]
  for name in env.header.moduleData[index]!.constNames do
    let some info := env.find? name | throwError "missing declaration {name}"
    if info.isTheorem then
      rows := rows.push (Json.mkObj [("theorem", toJson name.toString), ("statement", toJson (← statement info)),
        ("axioms", toJson ((← collectAxioms name).map Name.toString))])
  return .arr rows

private unsafe def values (facts : Facts) : CoreM Json := do
  let mut operations := #[]
  let mut constructors := #[]
  let mut policies := #[]
  let docs := entriesOf entryDocumentation facts.env
  let generated := (entriesOf moduleBuildRegistry facts.env).map (·.contractName)
  for name in entriesOf contractRegistry facts.env do
    let contract ← Evaluation.evalComplete Contract ``Contract name
    if facts.env.getModuleIdxFor? name == facts.env.getModuleIdx? facts.module then
      for ep in contract.entrypoints do
        let view := PublicView.operation name ep (some facts.env) (some contract.state)
        let row := view.report.setObjVal! "sites" (← entrySites facts.env name ep)
        let doc := docs.findSome? fun (owner, entryName, text) =>
          if owner == name && entryName == ep.name then some text else none
        operations := operations.push (if generated.contains name then row else
          row.setObjVal! "documentation" (toJson doc))
      constructors := constructors.push (name.toString, location contract.span)
    for (subject, r) in facts.registered do
      if subject == name then
        let policy ← Evaluation.evalComplete AuditPolicy ``AuditPolicy r.policy
        let some ep := contract.entrypoints[policy.subject.entrypoint.val]?
          | throwError "invalid registered operation"
        let some index := facts.env.getModuleIdxFor? r.proof | throwError "missing module for {r.proof}"
        policies := policies.push (Json.mkObj [
          ("proofModule", toJson facts.env.header.moduleNames[index.toNat]!.toString),
          ("operation", toJson s!"{name}.{ep.name}"),
          ("functional", toJson (r.role == .functional)),
          ("description", toJson (if r.role == .functional then policy.functionalGuarantee else policy.privacyGuarantee)),
          ("proof", toJson r.proof.toString), ("policy", toJson r.policy.toString)])
  return Json.mkObj [("constructors", Json.mkObj constructors.toList), ("operations", .arr operations), ("registered", .arr policies)]

end Noctium

open Lean Noctium in
unsafe def main (args : List String) : IO Unit := do
  let directory :: name :: modules := args | throw (IO.userError "expected a module directory and name")
  let artifacts : NameMap ImportArtifacts := modules.foldl (init := {}) fun found name =>
    found.insert name.toName ⟨#[#[System.FilePath.mk directory / (name.replace "." "/" ++ ".olean")]]⟩
  let module := name.toName
  let env ← importModules #[`Noctium.Compiler, `Noctium.Verification, module] {} (loadExts := Bool.false) (arts := artifacts)
  let facts : Facts := ⟨module, env, ← IO.ofExcept (registrations env)⟩
  IO.println (Json.mkObj [("axioms", ← inModule env (theorems env module)),
    ("imports", toJson (env.header.moduleNames.map Name.toString))]).compress
  (← IO.getStdout).flush
  IO.println (← inModule env (values facts)).compress
