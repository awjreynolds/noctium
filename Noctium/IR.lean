import Noctium.IR.ConstructorValidation
import Noctium.IR.EntrypointValidation

namespace Noctium

open IR

def Contract.validate (caps : Capabilities) (c : Contract) : Except Diagnostic Unit := do
  if !uniqueNames (c.state.map (·.name)) then
    throw {span := c.span, message := "duplicate state declaration"}
  if !uniqueNames (c.entrypoints.map (·.name)) then
    throw {span := c.span, message := "duplicate contract entrypoint"}
  for decl in c.state do
    if decl.sealed && !(match decl.kind with
        | .cell _ | .map .. | .opaqueString | .tree (.composite ..) => true
        | kind => kind.isDefaultEmptyRoot) then
      throw {span := decl.span, message := "only cells, maps, checked record Cells, root Counters, root scalar Lists and root Sets can be sealed"}
    if decl.kind == .opaqueString && !decl.sealed then
      throw {span := decl.span, message := "OpaqueString state must be sealed"}
    let validations := match decl.kind with
      | .cell ty => [validateCellOrKeyScalar caps ty]
      | .map keyTy valueTy => [validateCellOrKeyScalar caps keyTy, validateStateScalar caps valueTy]
      | _ => []
    for validation in validations do
      match validation with
      | .error message => throw {span := decl.span, message}
      | .ok _ => pure ()
    if let .tree schema := decl.kind then
      match schema.validateCellRoot caps with
      | .error message => throw {span := decl.span, message}
      | .ok _ => pure ()
    if let some depth := decl.kind.merkleTreeDepth? then
      unless 2 ≤ depth && depth ≤ 32 do
        throw {span := decl.span, message := "MerkleTree depth must be between 2 and 32"}
  if let some constructor := c.constructor then
    Constructor.validate (Entrypoint.validateEffectBindings caps c.state) caps c.state constructor c.span
  for entry in c.entrypoints do entry.validate caps c.state

end Noctium
