import Noctium.IR.Circuit
import Noctium.IR.ExpressionValidation

namespace Noctium

private def Ty.validateTransport (caps : Capabilities) (ty : Ty)
    (fieldBudget : Nat) : Except String Unit := do
  ty.validate caps
  if let .bytes length := ty then
    unless bytesChunkCount length ≤ fieldBudget do
      throw "fixed byte transport exceeds the native field budget"

/-- Preserve first constraint diagnostic and source span in list order. -/
def validateConstraints (caps : Capabilities) (env : TypeEnv) (span : SourceSpan) :
    List (Expr .bool) → Except Diagnostic Unit
  | [] => .ok ()
  | condition :: rest =>
    match condition.validate caps env with
    | .error message => .error {span, message}
    | .ok _ => validateConstraints caps env span rest

def Circuit.validate (caps : Capabilities) (c : Circuit) : Except Diagnostic Unit := do
  if !uniqueNames (c.inputs.map (·.name)) then
    throw {span := c.span, message := "duplicate circuit input"}
  let env := c.inputs.map fun i => (i.name, i.ty)
  for input in c.inputs do
    let validation := input.ty.validateTransport caps nativeInputLimit
    match validation with
    | .error message => throw {span := input.span, message}
    | .ok _ => pure ()
  if !uniqueNames (c.inputs.flatMap Input.nativeIdentifiers) then
    throw {span := c.span, message := "input names collide after native byte expansion"}
  let projections := c.inputs.flatMap Input.publicProjectionIdentifiers
  if !uniqueNames projections || projections.any (fun name =>
      c.inputs.any (fun input => input.name == name)) then
    throw {span := c.span, message := "input names collide with generated typed curve public projections"}
  if !uniqueNames (c.outputs.map (·.name)) then
    throw {span := c.span, message := "duplicate circuit output"}
  validateConstraints caps env c.span c.constraints
  for output in c.outputs do
    match output.ty.validate caps with
    | .error message => throw {span := output.span, message}
    | .ok _ => pure ()
    if (env.lookup output.name).isSome then
      throw {span := output.span, message := s!"output '{output.name}' shadows a circuit input"}
    match output.value.validate caps env with
    | .error message => throw {span := output.span, message}
    | .ok _ => pure ()

end Noctium
