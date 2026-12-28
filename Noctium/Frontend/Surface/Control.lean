import Noctium.Frontend.Syntax

namespace Noctium.Surface
open Lean

inductive CallbackStep (α : Type)
  | bind (site : TSyntax `noctium_callback_step) (name : Ident) (value : α)
  | require (site : TSyntax `noctium_callback_step) (condition : α) (message : TSyntax `str)

inductive CallValue (α : Type)
  | single (value : α)
  | fields (site : TSyntax `nlcallvalue) (label : Ident) (values : List α)

inductive Callee
  | reference
  | contract (contract : Ident)
  | interface (contract interface : Ident)

structure CallCommitment (α : Type) where
  callee : Callee
  operation : TSyntax `str
  opening : α
  inputs : List (CallValue α)
  outputs : List (CallValue α)

inductive Control (α : Type)
  | name (name : Ident)
  | binding (name : Ident) (value body : α)
  | block (steps : List (CallbackStep α)) (result : α)
  | map (sequences : List α) (parameters : List Ident) (body : α)
  | fold (initial : α) (sequences : List α) (parameters : List Ident) (body : α)
  | assertThen (condition : α) (message : TSyntax `str) (body : α)
  | assertUnit (condition : α) (message : TSyntax `str)
  | disclose (value : α)
  | copyValue (value : α)
  | assumeFreshOpening (value : α)
  | tupleAt (tuple : Ident) (index : TSyntax `num)
  | call (function : Ident) (arguments : List α)
  | witness (function : Ident) (arguments : List α)
  | commitment (form : CallCommitment α)

private def callbackSteps (steps : Array (TSyntax `noctium_callback_step)) :
    Option (List (CallbackStep (TSyntax `nlexpr))) :=
  steps.toList.mapM fun (site : TSyntax `noctium_callback_step) =>
    match site with
    | `(noctium_callback_step| let $name:ident := $value:nlexpr) =>
      some (.bind site name value)
    | `(noctium_callback_step| assert $condition:nlexpr, $message:str) =>
      some (.require site condition message)
    | _ => none

private def callValues (values : Array (TSyntax `nlcallvalue)) :
    Option (List (CallValue (TSyntax `nlexpr))) :=
  values.toList.mapM fun (site : TSyntax `nlcallvalue) =>
    match site with
    | `(nlcallvalue| $label:ident := fields($values,*)) =>
      some (.fields site label values.getElems.toList)
    | `(nlcallvalue| $value:nlexpr) => some (.single value)
    | _ => none

private def commitment (callee : Callee) (operation : TSyntax `str) (opening : TSyntax `nlexpr)
    (inputs outputs : Array (TSyntax `nlcallvalue)) : Option (Control (TSyntax `nlexpr)) := do
  let inputs ← callValues inputs
  let outputs ← callValues outputs
  pure (.commitment {callee, operation, opening, inputs, outputs})

def readControl (source : TSyntax `nlexpr) : Option (Control (TSyntax `nlexpr)) :=
  match source with
  | `(nlexpr| $name:ident) => some (.name name)
  | `(nlexpr| let $name:ident := $value:nlexpr in $body:nlexpr) => some (.binding name value body)
  | `(nlexpr| do $steps:noctium_callback_step* return $result:nlexpr end) =>
    (Control.block · result) <$> callbackSteps steps
  | `(nlexpr| map([$sequences,*], fun $parameters:ident* => $body)) =>
    some (.map sequences.getElems.toList parameters.toList body)
  | `(nlexpr| fold($initial, [$sequences,*], fun $parameters:ident* => $body)) =>
    some (.fold initial sequences.getElems.toList parameters.toList body)
  | `(nlexpr| assert($condition, $message:str, $body)) => some (.assertThen condition message body)
  | `(nlexpr| assert($condition, $message:str)) => some (.assertUnit condition message)
  | `(nlexpr| disclose($value)) => some (.disclose value)
  | `(nlexpr| copyValue($value)) => some (.copyValue value)
  | `(nlexpr| assumeFreshOpening($value)) => some (.assumeFreshOpening value)
  | `(nlexpr| tupleAt($tuple:ident, $index:num)) => some (.tupleAt tuple index)
  | `(nlexpr| $function:ident($arguments:nlexpr,*)) =>
    some (.call function arguments.getElems.toList)
  | `(nlexpr| witness $function:ident($arguments:nlexpr,*)) =>
    some (.witness function arguments.getElems.toList)
  | `(nlexpr| callCommitment($operation:str, $opening, [$inputs,*], [$outputs,*])) =>
    commitment .reference operation opening inputs.getElems outputs.getElems
  | `(nlexpr| callCommitment($contract:ident, $operation:str, $opening, [$inputs,*],
      [$outputs,*])) =>
    commitment (.contract contract) operation opening inputs.getElems outputs.getElems
  | `(nlexpr| callCommitment($contract:ident, $interface:ident, $operation:str, $opening,
      [$inputs,*], [$outputs,*])) =>
    commitment (.interface contract interface) operation opening inputs.getElems outputs.getElems
  | _ => none

end Noctium.Surface
