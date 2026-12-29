import Noctium.Helpers.ProgramAnalysis
import Noctium.Semantics

namespace Noctium.Helpers

open Noctium.Helpers.Internal

private abbrev TraceValue := Option ScalarPolicy.Value
private abbrev TraceEnv := List (String × TraceValue)
private structure TraceState where
  events : List String := []
  remaining : Nat
  deriving Inhabited

private abbrev TraceM := StateT TraceState (Except Diagnostic)

private def spendTrace (span : SourceSpan) : TraceM Unit := do
  let state ← get
  if state.remaining == 0 then liftM (resource span "evaluation steps")
  set {state with remaining := state.remaining - 1}

private def traceScalar (span : SourceSpan) (value : TraceValue) : TraceM ScalarPolicy.Value :=
  match value with
  | some value => pure value
  | none => liftM (fail span "unit used as scalar in helper trace")

private def traceType : TraceValue → ResultType
  | none => .unit
  | some value => .scalar (match value.kind with
    | .native => .native | .bool => .bool | .uint m => .uint m | .bytes length => .bytes length
    | .opaqueBytes => .opaqueBytes
    | .jubjubScalar => .jubjubScalar | .jubjubPoint => .jubjubPoint
    | .foreign kind => .foreign kind)

private def traceCast (span : SourceSpan) (value : TraceValue) (ty : ResultType) : TraceM TraceValue := do
  match ty with
  | .unit => pure none
  | .scalar ty =>
    if ty.isForeign then liftM (fail span "foreign helper evaluation requires the native control runtime")
    let value ← traceScalar span value
    some <$> liftM (liftError span (ScalarPolicy.cast value ty.scalarKind))
  | .composite _ => liftM (fail span "aggregate helper trace is unavailable")

mutual
  private partial def traceTerm (program : Program) (ctx : EvalContext) (scope : Nat)
      (env : TraceEnv) (span : SourceSpan) (term : Term) : TraceM TraceValue := do
    spendTrace span
    match term with
    | .unit => pure none
    | .native n => pure (some ⟨.native, n⟩)
    | .bool b => pure (some ⟨.bool, if b then 1 else 0⟩)
    | .uint m n => pure (some ⟨.uint m, n⟩)
    | .opaqueBytesEmpty | .opaqueStringEmpty =>
      liftM (fail span "opaque helper evaluation requires the native control runtime")
    | .foreignConstant .. => liftM (fail span "foreign helper evaluation requires the native control runtime")
    | .ref name =>
      let some value := env.lookup name | liftM (fail span "unbound helper trace value")
      pure value
    | .binary op left right =>
      let left ← traceTerm program ctx scope env span left >>= traceScalar span
      let right ← traceTerm program ctx scope env span right >>= traceScalar span
      some <$> liftM (liftError span (ScalarPolicy.evaluate op left right))
    | .boolAnd left right | .boolOr left right | .boolXor left right => do
      let left ← traceTerm program ctx scope env span left >>= traceScalar span
      let right ← traceTerm program ctx scope env span right >>= traceScalar span
      let leftBool := left.number != 0
      let rightBool := right.number != 0
      let result ← match term with
        | .boolAnd .. => pure (leftBool && rightBool)
        | .boolOr .. => pure (leftBool || rightBool)
        | .boolXor .. => pure (leftBool != rightBool)
        | _ => liftM (fail span "invalid eager Boolean trace term")
      pure (some ⟨.bool, if result then 1 else 0⟩)
    | .cast target value =>
      let value ← traceTerm program ctx scope env span value
      traceCast span value (.scalar target)
    | .castNominalUInt target value =>
      let value ← traceTerm program ctx scope env span value
      traceCast span value (.scalar (.uint target.maximum))
    | .castNominalField _ value => do
      let value ← traceTerm program ctx scope env span value
      traceCast span value (.scalar .native)
    | .ult left right =>
      let left ← traceTerm program ctx scope env span left >>= traceScalar span
      let right ← traceTerm program ctx scope env span right >>= traceScalar span
      pure (some ⟨.bool, if left.number < right.number then 1 else 0⟩)
    | .eq left right =>
      let left ← traceTerm program ctx scope env span left
      let right ← traceTerm program ctx scope env span right
      let ty ← liftM (common span (← liftM (scalar span (traceType left)))
        (← liftM (scalar span (traceType right))))
      let left ← traceCast span left (.scalar ty)
      let right ← traceCast span right (.scalar ty)
      pure (some ⟨.bool, if left == right then 1 else 0⟩)
    | .select condition yes no =>
      let condition ← traceTerm program ctx scope env span condition >>= traceScalar span
      let yes ← traceTerm program ctx scope env span yes
      let no ← traceTerm program ctx scope env span no
      let ty ← liftM (common span (← liftM (scalar span (traceType yes)))
        (← liftM (scalar span (traceType no))))
      traceCast span (if condition.number == 0 then no else yes) (.scalar ty)
    | .ite condition yes no =>
      let condition ← traceTerm program ctx scope env span condition >>= traceScalar span
      let result ← traceTerm program ctx scope env span (if condition.number == 0 then no else yes)
      let info ← liftM (inferTerm 128 program scope (env.map fun (name, value) => (name, traceType value)) span term)
      traceCast span result info.ty
    | .andThen left right =>
      let left ← traceTerm program ctx scope env span left >>= traceScalar span
      if left.number == 0 then pure (some left) else traceTerm program ctx scope env span right
    | .orElse left right =>
      let left ← traceTerm program ctx scope env span left >>= traceScalar span
      if left.number != 0 then pure (some left) else traceTerm program ctx scope env span right
    | .witness .. | .witnessCall .. => liftM (fail span "registered witness execution requires the portable control runtime")
    | .disclose _ value => traceTerm program ctx scope env span value
    | .poseidon2 domain left right =>
      let left ← traceTerm program ctx scope env span left >>= traceScalar span
      let right ← traceTerm program ctx scope env span right >>= traceScalar span
      let result ← liftM (liftError span (ctx.poseidon2 domain left.number right.number))
      let value : ScalarPolicy.Value := ⟨.native, result⟩
      liftM (liftError span value.validate)
      pure (some value)
    -- Curve terms still need the portable control runtime to produce a point,
    -- but trace every ordered field argument before reporting that boundary.
    | .curve operation arguments => do
      liftM (validateCurveArity span operation arguments)
      if arguments.length > curveArgumentLimit ({} : Limits) operation then
        liftM (resource span "curve arguments")
      let (expected, _) := operation.signature
      unless arguments.length == expected.length do
        liftM (fail span s!"{operation.operationName} argument count mismatch")
      let values ← arguments.mapM (traceTerm program ctx scope env span)
      for (value, expectedType) in values.zip expected do
        unless traceType value == .scalar expectedType do
          liftM (fail span s!"{operation.operationName} argument type mismatch")
      liftM (fail span s!"{operation.operationName} helper evaluation requires the native control runtime")
    -- shortcut: byte traces need ordered byte values; extend the trace model before enabling them.
    | .bytes32Literal _ | .bytes .. | .bytesAt .. =>
      liftM (fail span "byte-string helper evaluation requires the qualified native control runtime")
    | .call name arguments =>
      let values ← arguments.mapM (traceTerm program ctx scope env span)
      let declaration ← liftM (resolveUnchecked program scope name (values.map traceType) span)
      traceCall program ctx declaration values
    | .composite .. | .project .. | .index .. => liftM (fail span "aggregate helper trace is unavailable")
    | .effect _ label result =>
      let result ← traceTerm program ctx scope env span result
      modify fun state => {state with events := label :: state.events}
      pure result
    | .at span value => traceTerm program ctx scope env span value

  private partial def traceCall (program : Program) (ctx : EvalContext) (declaration : Declaration)
      (values : List TraceValue) : TraceM TraceValue := do
    spendTrace declaration.span
    let env ← (declaration.parameters.zip values).mapM fun (parameter, value) => do
      spendTrace declaration.span
      pure (parameter.name, ← traceCast declaration.span value (.scalar parameter.ty))
    traceBody program ctx declaration env declaration.body

  private partial def traceBody (program : Program) (ctx : EvalContext) (declaration : Declaration)
      (env : TraceEnv) (body : List Statement) : TraceM TraceValue := do
    pure (← traceBlock program ctx declaration env body).2

  private partial def traceBlock (program : Program) (ctx : EvalContext) (declaration : Declaration)
      (env : TraceEnv) (body : List Statement) : TraceM (Bool × TraceValue) := do
    spendTrace declaration.span
    match body with
    | [] => pure (false, none)
    | .return none :: _ => pure (true, none)
    | .return (some value) :: _ =>
      let value ← traceTerm program ctx declaration.id.scope env declaration.span value
      pure (true, ← traceCast declaration.span value declaration.result)
    | .bind name ty value :: rest =>
      let value ← traceTerm program ctx declaration.id.scope env declaration.span value
      let value ← traceCast declaration.span value ty
      traceBlock program ctx declaration ((name, value) :: env) rest
    | .evaluate value :: rest =>
      discard (traceTerm program ctx declaration.id.scope env declaration.span value)
      traceBlock program ctx declaration env rest
    | .assert condition _ :: rest =>
      let condition ← traceTerm program ctx declaration.id.scope env declaration.span condition >>= traceScalar declaration.span
      unless condition.number == 1 do liftM (fail declaration.span "helper assertion failed")
      traceBlock program ctx declaration env rest
    | .branch condition yes no :: rest =>
      let condition ← traceTerm program ctx declaration.id.scope env declaration.span condition >>= traceScalar declaration.span
      let result ← traceBlock program ctx declaration env (if condition.number == 0 then no else yes)
      if result.1 then pure result else traceBlock program ctx declaration env rest
    | .forRange index start stop loopBody :: rest => do
      unless flatStaticAssertionSequence loopBody do
        liftM (fail declaration.span "unprepared finite range reached helper trace")
      discard (liftM (validateRangeBounds declaration.span index start stop))
      for value in [start:stop] do
        spendTrace declaration.span
        spendTrace declaration.span
        spendTrace declaration.span
        let indexValue ← traceTerm program ctx declaration.id.scope env declaration.span
          (.native value)
        let indexValue ← traceCast declaration.span indexValue (.scalar .native)
        let loopEnv := (index, indexValue) :: env
        for loopStatement in loopBody do
          match loopStatement with
          | .assert condition _ => do
            spendTrace declaration.span
            let condition ← traceTerm program ctx declaration.id.scope loopEnv
              declaration.span condition >>= traceScalar declaration.span
            unless condition.number == 1 do
              liftM (fail declaration.span "helper assertion failed")
          | _ => liftM (fail declaration.span "unprepared finite range reached helper trace")
      traceBlock program ctx declaration env rest
    | .readCell .. :: _ =>
      liftM (fail declaration.span "ledger reads require the native contract runtime")
    | .writeCell .. :: _ =>
      liftM (fail declaration.span "ledger writes require the native contract runtime")
    | .readMap .. :: _ | .readMember .. :: _ =>
      liftM (fail declaration.span "ledger reads require the native contract runtime")
    | .writeMap .. :: _ =>
      liftM (fail declaration.span "ledger writes require the native contract runtime")
    | .emitEvent .. :: _ =>
      liftM (fail declaration.span "ledger events require the native contract runtime")
    | .claimContractCall .. :: _ =>
      liftM (fail declaration.span "contract call claims require the native contract runtime")
    | .claimShielded .. :: _ =>
      liftM (fail declaration.span "shielded claims require the native contract runtime")
    | .stage _ _ _ _ :: _ => liftM (fail declaration.span "private staging requires the portable control runtime")
end

/-- Deterministic effect fixtures validate source evaluation order separately
from native capability support. No witness callback or external side effect runs. -/
def traceWithLimits (limits : Limits) (program : Program) (ctx : EvalContext) (entryName : String)
    (inputs : List ScalarPolicy.Value) : Except Diagnostic (TraceValue × List String) := do
  let program ← prepareProgramWithLimits limits program
  discard (analyzeWithLimits limits program)
  let some entry := program.exports.find? (·.name == entryName) | fail {} "unknown helper trace entrypoint"
  let declaration ← lookup program entry.target entry.span
  unless inputs.length == entry.inputs.length do fail entry.span "helper trace input count mismatch"
  for (input, value) in entry.inputs.zip inputs do
    liftError input.span value.validate
    unless traceType (some value) == .scalar input.ty do fail input.span "helper trace input type mismatch"
  let (result, state) ← (traceCall program ctx declaration (inputs.map some)).run
    {remaining := limits.maxExecutionSteps}
  pure (result, state.events.reverse)

def trace (program : Program) (ctx : EvalContext) (entryName : String)
    (inputs : List ScalarPolicy.Value) : Except Diagnostic (TraceValue × List String) :=
  traceWithLimits {} program ctx entryName inputs

end Noctium.Helpers
