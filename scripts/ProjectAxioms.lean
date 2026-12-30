import Noctium.PublicView
import Noctium.Compiler
import Noctium.Verification

namespace Noctium
open Lean Verification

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
  let docs := entriesOf entryDocumentation facts.env
  let generated := (entriesOf moduleBuildRegistry facts.env).map (·.contractName)
  for name in entriesOf contractRegistry facts.env do
    let contract ← Evaluation.evalComplete Contract ``Contract name
    if facts.env.getModuleIdxFor? name == facts.env.getModuleIdx? facts.module then
      for ep in contract.entrypoints do
        let row := (PublicView.operation name ep (some facts.env) (some contract.state)).report
        let doc := docs.findSome? fun (owner, entryName, text) =>
          if owner == name && entryName == ep.name then some text else none
        operations := operations.push (if generated.contains name then row else
          row.setObjVal! "documentation" (toJson doc))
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
  let directory :: name :: modules := args | throw (IO.userError "expected a module directory and name")
  let artifacts : NameMap ImportArtifacts := modules.foldl (init := {}) fun found name =>
    found.insert name.toName ⟨#[#[System.FilePath.mk directory / (name.replace "." "/" ++ ".olean")]]⟩
  let module := name.toName
  let env ← importModules #[`Noctium.Compiler, `Noctium.Verification, module] {} (arts := artifacts)
  let facts : Facts := ⟨module, env, ← IO.ofExcept (registrations env)⟩
  IO.println (Json.mkObj [("axioms", ← inModule env (theorems env module)),
    ("imports", toJson (env.header.moduleNames.map Name.toString))]).compress
  (← IO.getStdout).flush
  IO.println (← inModule env (values facts)).compress
