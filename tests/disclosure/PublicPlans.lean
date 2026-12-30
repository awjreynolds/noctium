import Noctium.PublicCheck

namespace PublicPlans
open Noctium Lean Elab Command

private def explain (assertions : List SourceSpan) (ep : Entrypoint) (state : List StateDecl) (lines : List PublicView.Line) :
    Except String Backend.Impact.Plan := do
  let listed := lines.filter fun l => l.label == "call succeeded" || l.label == "condition not located" ||
    l.label.startsWith "success requires"
  for name in PublicView.constraintInputs ep.circuit do
    unless listed.any (·.dependencies.contains name) do throw s!"missing private condition {name}"
  let observations := lines.filter fun l => !l.label.startsWith "success requires " && l.label != "condition not located"
  let mut labels := observations.map (·.label)
  let mut plan : Backend.Impact.Plan := {}
  for arg in ep.callInputs do
    unless labels.head? == some s!"argument commitment {arg}" do throw s!"missing committed argument {arg}"
    labels := labels.drop 1
  for input in ep.circuit.inputs do
    if input.visibility == .public then
      unless labels.head? == some s!"public input {input.name}" do throw s!"missing input {input.name}"
      labels := labels.drop 1
      plan ← Backend.Impact.publicInputPlan [input] plan
  for site in assertions do
    let current := observations[observations.length - labels.length]?
    unless labels.head? == some "success requires" && current.map (·.span) == some site do
      throw "missing or misplaced success condition"
    labels := labels.drop 1
  for (effect, i) in ep.effects.zipIdx do
    let guard := ep.effectGuardAt i
    let expected := match Disclosure.describeEffect effect with
      | .proofConstraint .. => ["success requires"]
      | .publicEffect kind _ _ _ operands reads =>
        let parts := operands.flatMap (fun
          | .selector role .. | .payload role .. => [s!"  {kind} {role}"]
          | .path _ keys => keys.zipIdx.map fun (_, j) => s!"  {kind} key[{j}]")
        let whole := if (parts.isEmpty && reads.isEmpty) || kind == "requireAbsent" then [kind] else []
        guard.toList.map (fun _ => s!"guard {kind}") ++ whole ++ parts ++ reads.map (fun r => s!"  {kind} read {r}")
    unless labels.take expected.length == expected do throw s!"missing effect {i}: {expected}"
    labels := labels.drop expected.length
    plan ← Backend.Impact.appendEffectWithActivity state effect guard plan
  unless labels == ep.returns.map (fun out => s!"return commitment {out.name}") ++ ["call succeeded"] do
    throw "missing return or success"
  return plan

elab "#compare_public_plans" : command => do
  let env ← getEnv
  let root := (← IO.getEnv "PUBLIC_PLANS").getD ""
  if root.isEmpty then throwError "missing plan directory"
  for name in contractRegistry.getState env do
    unless env.isImportedConst name do
      let contract ← unsafe Evaluation.evalComplete Contract ``Contract name
      for ep in contract.entrypoints do
        let decl := (circuitDeclaration env name ep.circuit.name).toName
        let info := (circuitRegistry.getState env).find? (·.declName == decl)
        let assertions := match info.bind (·.sourceChecks) with
          | some checks => (checks.filter (·.assertion)).map (·.span)
          | none => ep.circuit.constraints.map fun _ => ep.circuit.span
        let view := PublicView.operation name ep (some env) (some contract.state)
        let .ok plan := explain assertions ep contract.state view.lines
          | throwError "unexplained public field in {name}.{ep.name}"
        if ep.name == "mint" && name.toString == "Mine" then
          for (line, index) in view.lines.zipIdx do
            let changed := view.lines.set index {line with label := "missing"}
            for broken in [changed, view.lines.eraseIdx index, view.lines.insertIdx index line] do
              match explain assertions ep contract.state broken with
              | .error reason =>
                unless reason.startsWith "missing input " || reason.startsWith "missing effect " ||
                    reason == "missing return or success" do
                  throwError "unexpected refusal for {line.label}: {reason}"
              | .ok _ => throwError "accepted mutated observation {line.label}"
          IO.println s!"refused {view.lines.length * 3} changes, removals and additions"
        let path := System.FilePath.mk root / Compiler.nativePlanFile name ep
        let actual ← IO.ofExcept (Json.parse (← IO.FS.readFile path))
        let standalone := (witnessRegistry.getState env).any (·.declaration == decl)
        let views := if standalone then [] else
          info.toList.flatMap (·.aggregateInputs)
        let expected := Compiler.nativePlanJson TargetProfile.current name contract.state contract.constructor
          (Passes.pruneEntrypoint ep) plan _root_.Bool.true views decl
        unless expected == actual do
          let fields := ((← IO.ofExcept actual.getObj?).toList ++ (← IO.ofExcept expected.getObj?).toList).map Prod.fst
          let changed := fields.eraseDups.filter fun key =>
            (actual.getObjVal? key).toOption != (expected.getObjVal? key).toOption
          throwError "unexplained plan fields {name}.{ep.name}: {changed}"
        IO.println s!"public plan {name}.{ep.name}: {plan.operations.length} operations, {view.lines.length} lines"

end PublicPlans
