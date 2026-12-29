import Noctium.Frontend.Core.Expression.Shared
import Noctium.Frontend.Surface.Control

namespace Noctium.Frontend.Core.Internal
open Lean Elab Command Surface

private abbrev Source := Surface.Tree
private abbrev Operand := Ty × TSyntax `term

private def fieldValues (role : String) (site : Syntax) (fields : List (String × Ty))
    (values : List (CallValue Source)) (views : List (String × List (String × Ty))) :
    CommandElabM (List (String × Source × Ty)) := do
  let mut views := views
  let mut scalars := fields
  let mut supplied := []
  for value in values do
    match value with
    | .fields fieldsSite label values =>
      let labelName := label.getId.toString
      let some fields := views.lookup labelName
        | throwErrorAt label "unknown or repeated aggregate call {role} '{labelName}'"
      if fields.length != values.length then
        throwErrorAt fieldsSite "callCommitment field count does not match aggregate {role} '{labelName}'"
      supplied := supplied ++ (fields.zip values).map fun ((name, type), value) =>
        (name, value, type)
      views := views.filter (·.1 != labelName)
    | .single value =>
      let (name, type) :: rest := scalars
        | throwErrorAt site "callCommitment {role} count does not match the callee"
      supplied := (name, value, type) :: supplied
      scalars := rest
  unless views.isEmpty && scalars.isEmpty do
    throwErrorAt site "callCommitment {role} count does not match the callee"
  pure supplied

private def callExpressions (role : String) (site : Syntax) (ordered : List (String × Ty))
    (views : List (String × List (String × Ty))) (values : List (CallValue Source)) :
    CommandElabM (List (String × Source × Ty)) := do
  let grouped := views.flatMap fun (_, fields) => fields.map Prod.fst
  let scalars := ordered.filter fun (name, _) => !grouped.contains name
  let supplied ← fieldValues role site scalars values views
  ordered.mapM fun (name, _) => do
    let some (value, type) := supplied.lookup name
      | throwErrorAt site "missing committed {role} field '{name}'"
    pure (name, value, type)

def commitmentHash (env : Bindings)
    (expected : Source → Ty → Option Name → Option NominalUIntType → CommandElabM (TSyntax `term))
    (interface : CallInterface) (form : CallCommitment Source) (site : Source) :
    CommandElabM Operand := do
  unless interface.argumentNominalFields.isEmpty && interface.resultNominalFields.isEmpty do
    throwErrorAt site "nominal Field interface values are unsupported in callCommitment"
  let arguments ← callExpressions "argument" site interface.argumentFields
    interface.argumentViews form.inputs
  let results ← callExpressions "result" site interface.resultFields
    interface.resultViews form.outputs
  let argumentPayload := arguments.map fun (name, value, type) =>
    (value, type, interface.argumentContractRefs.lookup name,
      interface.argumentNominalUInts.lookup name)
  let resultPayload := results.map fun (name, value, type) =>
    (value, type, interface.resultContractRefs.lookup name,
      interface.resultNominalUInts.lookup name)
  let payload := [(form.opening, Ty.native, none, none)] ++ argumentPayload ++ resultPayload
  let values ← payload.mapM fun (part, type, contractRef, nominalUInt) =>
    return (← expected part type contractRef nominalUInt, type)
  let rec bindFields (index : Nat) (fields : List (TSyntax `term)) :
      List (TSyntax `term × Ty) → CommandElabM (Unit × TSyntax `term)
    | [] => return ((), ← `(Noctium.Expr.transientHash (List.flatten [$(fields.toArray),*])))
    | (value, type) :: rest =>
      bindExpression env s!"_noctium_call_{index}_0" type value (fields ++ rest.map (·.1))
        fun reference => do
          bindFields (index + 1) (fields ++ [← `(Noctium.Expr.nativeCallFields $reference)]) rest
  return (.native, (← bindFields 0 [] values).2)

private def calledInterface (callee : Callee) (operation : TSyntax `str) (site : Source) :
    CommandElabM CallInterface := do
  let methods := fun (contract : Name) => do
    pure ((← interfaceMethods contract).find? (·.operation == operation.getString))
  match callee with
  | .reference => throwErrorAt site "unsupported Noctium expression"
  | .contract callee => do
    let contract ← liftCoreM <| resolveGlobalConstNoOverload callee
    unless (contractRegistry.getState (← getEnv)).contains contract do
      throwErrorAt callee "callCommitment requires a declared callee contract"
    let some interface ← methods contract
      | throwErrorAt operation "callCommitment requires a declared callee entrypoint"
    pure interface
  | .interface callee interface => do
    let contract ← liftCoreM <| resolveGlobalConstNoOverload callee
    let name ← liftCoreM <| resolveGlobalConstNoOverload interface
    let implementations := interfaceImplementationRegistry.getState (← getEnv)
    unless implementations.any (fun item =>
        item.contract == contract && item.interface == name) do
      throwErrorAt interface s!"contract '{contract}' does not implement interface '{name}'"
    let some interface ← methods name
      | throwErrorAt operation s!"interface '{name}' has no entry '{operation.getString}'"
    pure interface

def lowerCommitment (env : Bindings) (lower : Lower) (form : CallCommitment Source)
    (site : Source) : CommandElabM Operand := do
  let interface ← calledInterface form.callee form.operation site
  unless interface.argumentContractRefs.isEmpty && interface.resultContractRefs.isEmpty do
    throwErrorAt site
      "typed contract reference values require an interface-based claimContractCall"
  unless interface.argumentNominalUInts.isEmpty && interface.resultNominalUInts.isEmpty do
    throwErrorAt site "nominal UInt interface values require a typed contract reference"
  commitmentHash env (fun value type _ _ => lowerAs lower value type) interface form site

end Noctium.Frontend.Core.Internal
