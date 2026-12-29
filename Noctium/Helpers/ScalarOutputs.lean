import Noctium.Helpers.LoopPatterns
import Noctium.Helpers.LoweringState

namespace Noctium.Helpers

open Noctium.Helpers.Internal

def Internal.scalarReturnLayout (program : Program) (declaration : Declaration)
    (bindings : List String) : Except Diagnostic (List (String × String × Ty)) := do
  if bindings.isEmpty then return []
  let .composite (.structure id) := declaration.result
    | fail declaration.span "scalar output group requires a structure"
  let some layout := program.composites.structures.find? (·.id == id)
    | fail declaration.span "missing scalar output layout"
  let some (.return (some (.composite (.structure result) leaves))) := declaration.body.getLast?
    | fail declaration.span "expected a final scalar output group"
  unless result == id && layout.fields.length == bindings.length do
    fail declaration.span "scalar output layout mismatch"
  unless (rejectLoopReturns declaration.span ({} : Limits).maxExecutionSteps declaration.body.dropLast).isOk do
    fail declaration.span "scalar output group requires a single final return"
  let mut remaining := leaves
  let mut outputs := []
  for (field, binding) in layout.fields.zip bindings do
    let ty ← match field.type with
      | .bytes length => do
        for i in [:length] do
          let .cast .native (.bytesAt (.ref name) index) :: rest := remaining
            | fail field.span "expected a scalar byte output"
          unless name == binding && index == i do fail field.span "scalar byte output order mismatch"
          remaining := rest
        pure (Ty.bytes length)
      | .scalar ty => do
        let .ref name :: rest := remaining | fail field.span "expected a scalar output reference"
        unless name == binding do fail field.span "scalar output binding mismatch"
        remaining := rest
        pure ty
      | _ => fail field.span "unexpected aggregate in scalar output group"
    outputs := outputs ++ [(field.name, binding, ty)]
  unless remaining.isEmpty do fail declaration.span "unexpected trailing scalar output fields"
  return outputs

def Internal.scalarReturns (span : SourceSpan) (type : ResultType)
    (layout : List (String × String × Ty)) (env : LowerEnv) : LowerM Lowered := do
  let .composite group := type | liftD (fail span "expected a scalar output group")
  let values ← layout.mapM fun (_, binding, ty) => do
    let some value := env.lookup binding | liftD (fail span "missing scalar output binding")
    unless value.ty == .scalar ty do liftD (fail span "scalar output type mismatch")
    pure value.scalar
  pure (aggregateValue group values)

end Noctium.Helpers
