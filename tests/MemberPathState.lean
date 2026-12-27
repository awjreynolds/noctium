import Noctium.Backend.Impact
import Noctium.Frontend

/-! `memberPath` reads the tree states of the source evaluator. A flat map is not one of them, so
validation refuses it and names `readMember`, which the source form `member` already uses there. -/

open scoped Noctium
open Noctium

noctium_circuit memberPathInputs where
  public owner : Bytes32
end

noctium_contract MemberPathState where
  map flat : Bytes32 => Bool
  tree nested : Bytes32 => Bytes32 => Bool

  entry inFlat uses memberPathInputs where
    member flat[owner] as known
    return found : Bool := known
  end

  entry inNested uses memberPathInputs where
    member nested[owner][owner] as known
    return found : Bool := known
  end
end

private def memberEntry (name : String) : Entrypoint :=
  (MemberPathState.entrypoints.find? (·.name == name)).getD
    {name := "missing", circuit := {name := "missing"}}

private def refusal := "memberPath requires a tree state; use readMember for the map 'flat'"

/-- The entrypoint that asks the flat map through the tree operation. -/
private def misdirected (guard : Option (Expr .bool)) : Entrypoint :=
  {memberEntry "inNested" with
    effects := (memberEntry "inNested").effects.map fun
      | .memberPath _ destination keys => .memberPath "flat" destination (keys.take 1)
      | effect => effect
    effectGuards := [guard]}

#guard (memberEntry "inFlat").effects matches [.readMember "flat" ..]
#guard (memberEntry "inNested").effects matches [.memberPath "nested" ..]
#guard MemberPathState.entrypoints.all fun source =>
  (source.validate Capabilities.source MemberPathState.state).isOk &&
    (Backend.Impact.lower MemberPathState.state source).isOk
#guard [none, some (.bool Bool.true)].all fun guard =>
  match (misdirected guard).validate Capabilities.source MemberPathState.state with
  | .error diagnostic => diagnostic.message.contains refusal
  | .ok _ => Bool.false
