import Noctium.Backend.Impact
import Noctium.Compiler
import Noctium.Frontend

open Lean
open scoped Noctium
open Noctium

noctium_circuit nestedMapConstructorInputs where
  public owner : Bytes32
  public key : Native
end

noctium_contract NestedMapConstructor where
  tree values : Bytes32 => Native => Native

  constructor(owner : Bytes32, sibling : Bytes32, key : Native, value : Native) where
    insert values[disclose(owner)] := emptyMap
    insert values[disclose(owner)][disclose(key)] := disclose(value)
    insert values[disclose(sibling)] := emptyMap
  end

  entry inspect uses nestedMapConstructorInputs where
    member values[disclose(owner)][disclose(key)] as present
    read values[disclose(owner)][disclose(key)] as stored
    return found : Bool := present
    return result : Native := stored
  end

  entry contains uses nestedMapConstructorInputs where
    member values[disclose(owner)][disclose(key)] as present
    return found : Bool := present
  end
end

#guard (NestedMapConstructor.validate Capabilities.source).isOk

#guard match NestedMapConstructor.constructor with
  | some ctor =>
      match ctor.actions with
      | [.initializeNestedMap "values" (.mk (.bytes 32) (.disclose _ (.ref "owner"))),
          .insertNestedScalarMap "values"
            (.mk (.bytes 32) (.disclose _ (.ref "owner")))
            (.mk .native (.disclose _ (.ref "key"))) .native
            (.disclose _ (.ref "value")),
          .initializeNestedMap "values" (.mk (.bytes 32) (.disclose _ (.ref "sibling")))] =>
          _root_.Bool.true
      | _ => _root_.Bool.false
  | none => _root_.Bool.false

private def nestedMapConstructorEntry (name : String) : Entrypoint :=
  (NestedMapConstructor.entrypoints.find? (·.name == name)).getD
    {name := "missing", circuit := {name := "missing"}}

#guard (nestedMapConstructorEntry "inspect" |>.validate
  Capabilities.source NestedMapConstructor.state).isOk
#guard (nestedMapConstructorEntry "contains" |>.validate
  Capabilities.source NestedMapConstructor.state).isOk
#guard (Backend.Impact.lower NestedMapConstructor.state
  (nestedMapConstructorEntry "inspect")).isOk

private def nestedMapConstructorManifest : Except String (Array Json) := do
  let plan ← (Backend.Impact.lower NestedMapConstructor.state
    (nestedMapConstructorEntry "inspect")).mapError (·.message)
  let artifact := Compiler.nativePlanJson TargetProfile.current
    `NestedMapConstructor NestedMapConstructor.state NestedMapConstructor.constructor
    (nestedMapConstructorEntry "inspect") plan
  let ctorJson ← artifact.getObjVal? "constructor"
  (← ctorJson.getObjVal? "actions").getArr?

#guard match nestedMapConstructorManifest with
  | .ok #[first, second, third] =>
      first.getObjValD "kind" == toJson ("initializeNestedMap" : String) &&
      second.getObjValD "kind" == toJson ("insertNestedScalarMap" : String) &&
      third.getObjValD "kind" == toJson ("initializeNestedMap" : String) &&
      (second.getObjVal? "owner").isOk &&
      (second.getObjVal? "key").isOk &&
      (second.getObjVal? "value").isOk &&
      second.getObjValD "valueType" == toJson ("Native" : String)
  | _ => _root_.Bool.false

#guard match NestedMapConstructor.constructor with
  | some ctor =>
      match ctor.actions with
      | [first, .insertNestedScalarMap state _ key .native value, third] =>
          let badOwner : PathKey := .mk .native (.native 1)
          let invalid : Contract := {NestedMapConstructor with «constructor» := some {
            ctor with actions := [first,
              .insertNestedScalarMap state badOwner key .native value, third]}}
          match invalid.validate Capabilities.source with
          | .error message => message.message == "constructor nested Map key or value type mismatch"
          | .ok _ => _root_.Bool.false
      | _ => _root_.Bool.false
  | none => _root_.Bool.false
