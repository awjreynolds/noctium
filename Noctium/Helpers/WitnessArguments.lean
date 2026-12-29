import Noctium.Helpers.NameResolution
import Noctium.Helpers.ScalarOutputs
import Noctium.Types.ValueExpressions

namespace Noctium.Helpers

open Noctium.Helpers.Internal

namespace Internal

def lowerWitness (program : Program) (span : SourceSpan) (site name : String)
    (signature : WitnessSignature) (entryState : LowerState) (callGuard : Expr .bool)
    (arguments : List Lowered) : LowerM Lowered := do
  let mut bindings := []
  let mut constraints := arguments.flatMap (·.constraints)
  let mut recorded := []
  for (argument, parameter) in arguments.zip signature.parameters do
    let argument ← liftD (coerce span argument parameter.type)
    if entryState.recordSteps then
      let .scalar _ := parameter.type | liftD (fail span "unsupported non-scalar wallet argument")
      recorded := recorded ++ [(parameter.name, closedScalar entryState argument.scalar)]
    if parameter.type != .unit then
      let argumentComponents := components argument
      if argumentComponents.isEmpty then
        let binding ← freshTyped argument.scalar.ty
        recordLocal binding argument.scalar
        bindings := bindings ++ [(binding, argument.scalar)]
      else
        for component in argumentComponents do
          let binding ← freshTyped component.ty
          recordLocal binding component
          bindings := bindings ++ [(binding, component)]
  let leafTypes ← match signature.result with
    | .unit => pure []
    | .scalar type => pure [type]
    | .composite type => do
      let compiled ← liftD (checkedComposite program span type)
      pure (List.replicate compiled.checked.expandedLeaves Ty.native)
  let mut inputs := []
  let mut leaves := []
  for type in leafTypes do
    let inputName ← freshTyped type
    inputs := inputs ++ [inputName]
    leaves := leaves ++ [⟨type, Expr.ref inputName⟩]
    modify fun state => {state with
      witnessInputs := state.witnessInputs ++ [{name := inputName, ty := type, visibility := .private, span}]
      privateOrigins := state.privateOrigins ++ [(inputName,
        if signature.operation == "private_state.read.v1" then .privateState else .provider)]}
  if let .composite type := signature.result then
    let compiled ← liftD (checkedComposite program span type)
    let state ← get
    let nativeLeaves ← liftD (leaves.mapM (nativeOfScalar span))
    let checked ← liftD ((Types.checkNativeExpression compiled state.types
      nativeLeaves).mapError fun message => {span, message})
    modify fun state => {state with witnessConstraints := state.witnessConstraints ++ checked.constraints}
  let state ← get
  if state.guardActive then
    for (inputName, type) in inputs.zip leafTypes do
      if let .bytes length := type then
        unless length ≤ maxByteLiteralLength do
          liftD (fail span "byte default exceeds the materialization budget")
      let zero := GuardedExpression.zeroValue type
      let equal ← scalarEquality (.ref inputName) zero
      modify fun state => {state with witnessConstraints := state.witnessConstraints ++
        [Expr.select callGuard (.bool true) equal]}
  let value ← match signature.result with
    | .unit => pure unitValue
    | .scalar _ => pure {ty := signature.result, scalar := leaves.headD ⟨.bool, .bool true⟩}
    | .composite type => pure (aggregateValue type leaves)
  let binding : WitnessCallBinding := {
    ordinal := state.witnessCalls.length, site, name, path := state.callPath,
    result := signature.result, inputs, effectCount := state.ledgerEffects.length,
    guard := callGuard, guarded := state.guardActive}
  modify fun s => {s with witnessCalls := s.witnessCalls ++ [binding]}
  if state.recordSteps then
    modify fun s => {s with reversedSteps := .request binding recorded signature.privateKey :: s.reversedSteps}
  let types := (← get).types
  pure (bindings.foldr (fun (binding, component) body =>
    sequence types binding {ty := .scalar component.ty, scalar := component} body)
      {value with constraints})

end Internal
end Noctium.Helpers
