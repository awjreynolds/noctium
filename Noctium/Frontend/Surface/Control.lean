import Noctium.Frontend.Syntax

namespace Noctium.Surface
open Lean

/-- Returns the help line for a call that an operator writes, and nothing for other names. -/
def operatorHint (function : String) : String :=
  if function == "eq" then "\nhelp: Write a == b."
  else if function == "sub" then "\nhelp: Write a - b."
  else ""

inductive CallbackStep (α : Type)
  | bind (site : TSyntax `noctium_callback_step) (name : Ident) (value : α)
  | require (site : TSyntax `noctium_callback_step) (condition : α) (message : TSyntax `str)

def CallbackStep.parts : CallbackStep α → Option Ident × α
  | .bind _ name value => (some name, value)
  | .require _ condition _ => (none, condition)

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

inductive PublicAddressKind
  | contract
  | user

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
  | publicAddress (kind : PublicAddressKind) (value : α)

private def callbackSteps (read : TSyntax `nlexpr → α)
    (steps : Array (TSyntax `noctium_callback_step)) : Option (List (CallbackStep α)) :=
  steps.toList.mapM fun (site : TSyntax `noctium_callback_step) =>
    match site with
    | `(noctium_callback_step| let $name:ident := $value:nlexpr) =>
      some (.bind site name (read value))
    | `(noctium_callback_step| assert $condition:nlexpr, $message:str) =>
      some (.require site (read condition) message)
    | _ => none

private def callValues (read : TSyntax `nlexpr → α) (values : Array (TSyntax `nlcallvalue)) :
    Option (List (CallValue α)) :=
  values.toList.mapM fun (site : TSyntax `nlcallvalue) =>
    match site with
    | `(nlcallvalue| $label:ident := fields($values,*)) =>
      some (.fields site label (values.getElems.toList.map read))
    | `(nlcallvalue| $value:nlexpr) => some (.single (read value))
    | _ => none

private def commitment (read : TSyntax `nlexpr → α) (callee : Callee) (operation : TSyntax `str)
    (opening : α) (inputs outputs : Array (TSyntax `nlcallvalue)) : Option (Control α) := do
  let inputs ← callValues read inputs
  let outputs ← callValues read outputs
  pure (.commitment {callee, operation, opening, inputs, outputs})

def CallValue.children : CallValue α → List α
  | .single value => [value]
  | .fields _ _ values => values

def Control.children : Control α → List α
  | .name _ | .tupleAt .. => []
  | .disclose value | .copyValue value | .assumeFreshOpening value | .assertUnit value _
  | .publicAddress _ value => [value]
  | .binding _ value body | .assertThen value _ body => [value, body]
  | .block steps result => steps.map (·.parts.2) ++ [result]
  | .map sequences _ body => sequences ++ [body]
  | .fold initial sequences _ body => initial :: sequences ++ [body]
  | .call _ arguments | .witness _ arguments => arguments
  | .commitment {opening, inputs, outputs, ..} =>
    opening :: (inputs ++ outputs).flatMap CallValue.children

def readControl (read : TSyntax `nlexpr → α) (source : TSyntax `nlexpr) : Option (Control α) :=
  match source with
  | `(nlexpr| $name:ident) => some (.name name)
  | `(nlexpr| let $name:ident := $value:nlexpr in $body:nlexpr) =>
    some (.binding name (read value) (read body))
  | `(nlexpr| do $steps:noctium_callback_step* return $result:nlexpr end) =>
    (Control.block · (read result)) <$> callbackSteps read steps
  | `(nlexpr| map([$sequences,*], fun $parameters:ident* => $body)) =>
    some (.map (sequences.getElems.toList.map read) parameters.toList (read body))
  | `(nlexpr| fold($initial, [$sequences,*], fun $parameters:ident* => $body)) =>
    some (.fold (read initial) (sequences.getElems.toList.map read) parameters.toList (read body))
  | `(nlexpr| assert($condition, $message:str, $body)) =>
    some (.assertThen (read condition) message (read body))
  | `(nlexpr| assert($condition, $message:str)) => some (.assertUnit (read condition) message)
  | `(nlexpr| disclose($value)) => some (.disclose (read value))
  | `(nlexpr| copyValue($value)) => some (.copyValue (read value))
  | `(nlexpr| assumeFreshOpening($value)) => some (.assumeFreshOpening (read value))
  | `(nlexpr| tupleAt($tuple:ident, $index:num)) => some (.tupleAt tuple index)
  | `(nlexpr| $function:ident($arguments:nlexpr,*)) =>
    some (.call function (arguments.getElems.toList.map read))
  | `(nlexpr| witness $function:ident($arguments:nlexpr,*)) =>
    some (.witness function (arguments.getElems.toList.map read))
  | `(nlexpr| callCommitment($operation:str, $opening, [$inputs,*], [$outputs,*])) =>
    commitment read .reference operation (read opening) inputs.getElems outputs.getElems
  | `(nlexpr| callCommitment($contract:ident, $operation:str, $opening, [$inputs,*],
      [$outputs,*])) =>
    commitment read (.contract contract) operation (read opening) inputs.getElems outputs.getElems
  | `(nlexpr| callCommitment($contract:ident, $interface:ident, $operation:str, $opening,
      [$inputs,*], [$outputs,*])) =>
    commitment read (.interface contract interface) operation (read opening) inputs.getElems outputs.getElems
  | `(nlexpr| publicAddressContract($value)) => some (.publicAddress .contract (read value))
  | `(nlexpr| publicAddressUser($value)) => some (.publicAddress .user (read value))
  | _ => none

end Noctium.Surface
