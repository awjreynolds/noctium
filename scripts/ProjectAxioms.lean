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

unsafe def writeProjectAxioms (path : String) : Elab.Command.CommandElabM Unit := do
  let env ← getEnv
  let mut rows := #[]
  for (name, info) in env.constants.map₂ do
    if info.isTheorem then
      let used ← collectAxioms name
      rows := rows.push (Json.mkObj [("theorem", toJson name.toString),
        ("axioms", toJson (used.map Name.toString))])
  let mut operations := #[]
  let mut registered := #[]
  for name in contractRegistry.getState env do
    let contract ← Evaluation.evalComplete Contract ``Contract name
    unless env.isImportedConst name do
      operations := operations ++ (contract.entrypoints.map (operation name)).toArray
    for r in proofRegistry.getState env do
      let subject := mkApp (mkConst ``AuditPolicy.subject) (mkConst r.policy)
      let target := mkApp (mkConst ``Subject.contract) subject
      if let .ok Bool.true := Kernel.isDefEq env {} target (mkConst name) then
        unless (Audit.check env r.policy r.proof r.role).isOk do throwError "invalid proof registration"
        let policy ← Evaluation.evalComplete AuditPolicy ``AuditPolicy r.policy
        let some ep := contract.entrypoints[policy.subject.entrypoint.val]?
          | throwError "invalid registered operation"
        registered := registered.push (Json.mkObj [
          ("operation", toJson s!"{name}.{ep.name}"),
          ("functional", toJson (r.role == .functional)),
          ("description", toJson (if r.role == .functional then policy.functionalGuarantee else policy.privacyGuarantee)),
          ("proof", toJson r.proof.toString), ("policy", toJson r.policy.toString)])
  let report := Json.mkObj [("axioms", Json.arr rows), ("operations", Json.arr operations),
    ("registered", toJson registered), ("imports", toJson (env.header.moduleNames.map Name.toString))]
  IO.FS.writeFile path report.compress

end Noctium
