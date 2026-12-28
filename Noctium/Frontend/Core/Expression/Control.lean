import Noctium.AddressRole
import Noctium.Frontend.Core.Expression.Shared
import Noctium.Frontend.Surface.Control

namespace Noctium.Frontend.Core.Internal
open Lean Elab Command Surface

private abbrev Source := TSyntax `nlexpr
private abbrev Checked := Ty × TSyntax `term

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
    CommandElabM Checked := do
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

private def lowerCommitment (env : Bindings) (lower : Lower) (form : CallCommitment Source)
    (site : Source) : CommandElabM Checked := do
  let interface ← calledInterface form.callee form.operation site
  unless interface.argumentContractRefs.isEmpty && interface.resultContractRefs.isEmpty do
    throwErrorAt site
      "typed contract reference values require an interface-based claimContractCall"
  unless interface.argumentNominalUInts.isEmpty && interface.resultNominalUInts.isEmpty do
    throwErrorAt site "nominal UInt interface values require a typed contract reference"
  commitmentHash env (fun value type _ _ => lowerAs lower value type) interface form site

def lowerControl (lowerIn : Bindings → Lower) (env : Bindings) (site : Source) :
    Control Source → CommandElabM Checked
  | .name name =>
    match env.find? (·.1 == name.getId.toString) with
    | some (_, type, value) => pure (type, value)
    | none => do
      if let .str (.str .anonymous root) _ := name.getId then
        unless env.any (·.1.startsWith (root ++ ".")) do
          throwErrorAt name s!"unknown Noctium value '{name.getId}'. Use the projection inside the branch where '{root}' is bound"
      throwErrorAt name
        s!"unknown Noctium value '{name.getId}'{spellingHint name.getId.toString (env.map Prod.fst)}"
  | .binding name value body => do
    let (type, value) ← lowerIn env value
    let name := name.getId.toString
    bindExpression env name type value [] fun reference => lowerIn ((name, type, reference) :: env) body
  | .assertThen condition _ body => do
    let condition ← lowerAs (lowerIn env) condition .bool
    let (type, body) ← lowerIn env body
    pure (type, ← `(Noctium.Expr.assertE $condition $body))
  | .disclose value => do
    let (type, value) ← lowerIn env value
    pure (type, ← `(Noctium.Expr.disclose $(← spanTerm site) $value))
  | .copyValue value => do
    let (type, value) ← lowerIn env value
    pure (type, ← `(Noctium.Expr.copyValue $value))
  | .commitment form => lowerCommitment env (lowerIn env) form site
  | .call function _ =>
    let name := function.getId.toString
    let hint := if name.toLower.contains "hash" then
        "\nhelp: For a hash of Bytes32 use persistentHash32(...)."
      else ""
    throwErrorAt function s!"Unknown function '{name}'.{hint}"
  | .block .. | .map .. | .fold .. | .assertUnit .. | .assumeFreshOpening _ | .tupleAt ..
  | .witness .. => throwErrorAt site "unsupported Noctium expression"

def controlMayFail (mayFail : Source → _root_.Bool) : Control Source → _root_.Bool
  | .assertThen .. => Bool.true
  | .binding _ value body => mayFail value || mayFail body
  | .disclose value | .copyValue value => mayFail value
  | .commitment {callee := .contract _, opening, inputs, outputs, ..}
  | .commitment {callee := .interface _ _, opening, inputs, outputs, ..} =>
    let anyMayFail : CallValue Source → _root_.Bool
      | .single value => mayFail value
      | .fields _ _ values => values.any mayFail
    mayFail opening || inputs.any anyMayFail || outputs.any anyMayFail
  | .commitment {callee := .reference, ..} | .name _ | .block .. | .map .. | .fold ..
  | .assertUnit .. | .assumeFreshOpening _ | .tupleAt .. | .call .. | .witness .. => Bool.false

abbrev NamedTraces := List (String × LeafTrace × Option Ty)

def controlTrace (trace : NamedTraces → Source → CommandElabM (LeafTrace × Option Ty))
    (scope : NamedTraces) : Control Source → CommandElabM (LeafTrace × Option Ty)
  | .name name => pure ((scope.lookup name.getId.toString).getD (.raw, none))
  | .binding name value body => do trace ((name.getId.toString, ← trace scope value) :: scope) body
  | .disclose value | .copyValue value | .assumeFreshOpening value | .assertThen _ _ value =>
    trace scope value
  | .tupleAt .. | .assertUnit .. | .commitment _ => pure (.raw, none)
  | .block .. | .map .. | .fold .. | .call .. | .witness .. => pure (.undetermined, none)

end Noctium.Frontend.Core.Internal
