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

private def operation (name : Name) (ep : Entrypoint) : Json :=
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
    ("publicInputs", toJson ((inputs.filter exposed).map (·.name))),
    ("privateInputs", toJson ((inputs.filter (!exposed ·)).map (·.name))),
    ("publicValues", Json.mkObj [
      ("outputs", toJson (ep.circuit.outputs.map publication)),
      ("returns", toJson (ep.returns.map publication)), ("ledger", toJson ledger)])]

private def entriesOf [Inhabited σ] (ext : SimplePersistentEnvExtension α σ) (env : Environment) : Array α :=
  (Array.range env.header.moduleNames.size).flatMap fun index => ext.getModuleEntries env index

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
  let mut policies := #[]
  for name in entriesOf contractRegistry facts.env do
    let contract ← Evaluation.evalComplete Contract ``Contract name
    if facts.env.getModuleIdxFor? name == facts.env.getModuleIdx? facts.module then
      operations := operations ++ (contract.entrypoints.map (operation name)).toArray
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
  return Json.mkObj [("operations", .arr operations), ("registered", .arr policies)]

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
