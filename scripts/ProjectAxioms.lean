import Noctium.Compiler
import Noctium.Verification

namespace Noctium
open Lean Verification

private def publication (out : Output) : Json :=
  Json.mkObj [("name", toJson out.name), ("expression", NativeExpression.reportJson out.value)]

private def publicOperand : Disclosure.LedgerOperand → Json
  | .selector name sink value | .payload name sink value =>
    Json.mkObj [("name", toJson name), ("sink", toJson sink), ("expression", NativeExpression.reportJson value)]
  | .path sink keys => Json.mkObj [("sink", toJson sink),
      ("path", toJson (keys.map fun | .mk _ value => NativeExpression.reportJson value))]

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

private def ruleSites (env : Environment) (name : Name) (ep : Entrypoint) : Json := Id.run do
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
  return Json.mkObj [("circuit", toJson circuit), ("entry", toJson (messages name (some ep.name))),
    ("guards", toJson guards), ("declaration", location ep.circuit.span), ("operation", location ep.span)]

private def operation (env : Environment) (name : Name) (ep : Entrypoint) : Json :=
  let exposed := fun (i : Input) => i.visibility == .«public» || ep.callInputs.contains i.name
  let inputs := ep.circuit.inputs
  let ledger := ep.effects.zipIdx.filterMap fun (effect, index) =>
    match Disclosure.describeEffect effect with
    | .proofConstraint .. => none
    | .publicEffect kind _ _ sink operands reads =>
      some (Json.mkObj [("effect", toJson kind), ("sink", toJson sink),
        ("guard", toJson ((ep.effectGuardAt index).map NativeExpression.reportJson)),
        ("operands", toJson (operands.map publicOperand)), ("reads", toJson reads)])
  Json.mkObj [("name", toJson s!"{name}.{ep.name}"),
    ("sites", ruleSites env name ep), ("publicInputs", toJson ((inputs.filter exposed).map (·.name))),
    ("privateInputs", toJson ((inputs.filter (!exposed ·)).map (·.name))),
    ("publicValues", Json.mkObj [
      ("outputs", toJson (ep.circuit.outputs.map publication)),
      ("returns", toJson (ep.returns.map publication)), ("ledger", toJson ledger)])]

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

private def theorems (env : Environment) (module : Name) : CoreM Json := do
  let some index := env.getModuleIdx? module | throwError "missing module {module}"
  let mut rows := #[]
  for name in env.header.moduleData[index]!.constNames do
    if ((env.find? name).map (·.isTheorem)).getD Bool.false then
      rows := rows.push (Json.mkObj [("theorem", toJson name.toString),
        ("axioms", toJson ((← collectAxioms name).map Name.toString))])
  return .arr rows

private unsafe def values (facts : Facts) : CoreM Json := do
  let mut operations := #[]
  let mut constructors := #[]
  let mut policies := #[]
  for name in entriesOf contractRegistry facts.env do
    let contract ← Evaluation.evalComplete Contract ``Contract name
    if facts.env.getModuleIdxFor? name == facts.env.getModuleIdx? facts.module then
      operations := operations ++ (contract.entrypoints.map (operation facts.env name)).toArray
      constructors := constructors.push (name.toString, location contract.span)
    for (subject, r) in facts.registered do
      if subject == name then
        let policy ← Evaluation.evalComplete AuditPolicy ``AuditPolicy r.policy
        let some ep := contract.entrypoints[policy.subject.entrypoint.val]?
          | throwError "invalid registered operation"
        policies := policies.push (Json.mkObj [
          ("operation", toJson s!"{name}.{ep.name}"),
          ("functional", toJson (r.role == .functional)),
          ("description", toJson (if r.role == .functional then policy.functionalGuarantee else policy.privacyGuarantee)),
          ("proof", toJson r.proof.toString), ("policy", toJson r.policy.toString)])
  return Json.mkObj [("constructors", Json.mkObj constructors.toList), ("operations", .arr operations), ("registered", .arr policies)]

end Noctium

open Lean Noctium in
unsafe def main (args : List String) : IO Unit := do
  let directory :: modules := args | throw (IO.userError "expected a module directory")
  let artifacts : NameMap ImportArtifacts := modules.foldl (init := {}) fun found name =>
    found.insert name.toName ⟨#[#[System.FilePath.mk directory / (name.replace "." "/" ++ ".olean")]]⟩
  let mut facts := #[]
  let mut proved := #[]
  for name in modules do
    let module := name.toName
    let env ← importModules #[`Noctium.Compiler, `Noctium.Verification, module] {} (arts := artifacts)
    facts := facts.push ⟨module, env, ← IO.ofExcept (registrations env)⟩
    proved := proved.push (name, Json.mkObj [("axioms", ← inModule env (theorems env module)),
      ("imports", toJson (env.header.moduleNames.map Name.toString))])
  IO.println (Json.mkObj proved.toList).compress
  (← IO.getStdout).flush
  let mut evaluated := #[]
  for row in facts do
    evaluated := evaluated.push (row.module.toString, ← inModule row.env (values row))
  IO.println (Json.mkObj evaluated.toList).compress
