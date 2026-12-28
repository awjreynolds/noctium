import Noctium.Backend.Impact
import Noctium.Compiler
import Noctium.Frontend

open Lean
open scoped Noctium
open Noctium

noctium_circuit guardedConstructorListCounterRead where
end

noctium_contract GuardedConstructorListCounter where
  sealed counter total
  sealed list items : Native

  constructor(enabled : Bool, amount : UInt 16, first : Native) where
    when enabled increment total by amount
    when enabled pushFront items := first
  end

  entry readBack uses guardedConstructorListCounterRead where
    read total as currentAmount
    length items as currentLength
    headOrDefault items as (headPresent, headValue)
    return amountRead : UInt 64 := currentAmount
    return lengthRead : UInt 64 := currentLength
    returnMaybe head as (headPresent, headValue)
  end
end

private def readBackEntry : Entrypoint :=
  (GuardedConstructorListCounter.entrypoints.find? (·.name == "readBack")).getD
    {name := "missing", circuit := {name := "missing"}}

private def constructorMetadata (ctor : Noctium.Constructor) : Except String Json := do
  let plan ← (Backend.Impact.lower GuardedConstructorListCounter.state readBackEntry).mapError
    (·.message)
  let artifact := Compiler.nativePlanJson TargetProfile.current
    `GuardedConstructorListCounter GuardedConstructorListCounter.state (some ctor)
    readBackEntry plan
  artifact.getObjVal? "constructor"

private def constructorActions (metadata : Json) (name : String) : Array Json :=
  ((metadata.getObjVal? name).toOption.getD Json.null).getArr?.toOption.getD #[]

#guard (GuardedConstructorListCounter.validate Capabilities.source).isOk
#guard (readBackEntry.validate Capabilities.source GuardedConstructorListCounter.state).isOk

#guard match GuardedConstructorListCounter.constructor with
  | some {actions := [
      .counterIncrement {state := "total", amount := .cast _ (.ref "amount"),
        guard := some (.ref "enabled")},
      .step (.listPushFront "items" [] (.scalar .native) [.mk .native (.ref "first")])
        (some (.ref "enabled"))], ..} => _root_.Bool.true
  | _ => _root_.Bool.false

private def checkGuards (ctor : Noctium.Constructor) (expected : Option Json) : _root_.Bool :=
  match constructorMetadata ctor with
  | .ok metadata =>
    let actions := constructorActions metadata "actions"
    actions.size == 2 && actions.all (fun action => (action.getObjVal? "guard").toOption == expected)
  | .error _ => _root_.Bool.false

#guard match GuardedConstructorListCounter.constructor with
  | some ctor =>
    let unguarded := {ctor with actions := ctor.actions.map fun
      | .counterIncrement row => .counterIncrement {row with guard := none}
      | .step effect _ => .step effect none
      | other => other}
    checkGuards ctor (some (NativeExpression.toJson (.ref "enabled" : Expr .bool))) &&
      checkGuards unguarded none
  | none => _root_.Bool.false
