import Noctium.Frontend

open scoped Noctium
open Noctium

noctium_circuit guardedZeroWidthSetInputs where
  public memberValue : Bytes 0
  public adding : Bool
end

noctium_contract GuardedZeroWidthSet where
  set members : Bytes 0

  entry update uses guardedZeroWidthSetInputs where
    when adding insert members[memberValue]
    member members[memberValue] as present
    size members as count
    return containsMember : Bool := present
    return memberCount : UInt 64 := count
  end
end

private def guardedZeroWidthSetEntry : Entrypoint :=
  (GuardedZeroWidthSet.entrypoints.find? (·.name == "update")).getD
    {name := "missing", circuit := {name := "missing"}}

private def guardedZeroWidthSetContext : EvalContext := {
  modulus := Field.modulus
  poseidon2 := fun _ _ _ => .error "unused by guarded zero-width Set fixture"
}

#guard match guardedZeroWidthSetEntry.effects, guardedZeroWidthSetEntry.effectGuards with
  | .setInsert "members" _ :: _, some (.ref "adding") :: _ => _root_.Bool.true
  | _, _ => _root_.Bool.false

#guard
  let initial : LedgerState := {trees := [("members", .map [])]}
  let inputs enabled : EvalEnv :=
    [("memberValue", .bytes 0 []), ("adding", .bool enabled)]
  match guardedZeroWidthSetEntry.run guardedZeroWidthSetContext (inputs _root_.Bool.false) initial with
  | .ok (outputs, state) =>
    outputs.lookup "containsMember" == some (.bool _root_.Bool.false) &&
    outputs.lookup "memberCount" == some (.uint (2 ^ 64 - 1) 0) &&
    state == initial &&
    (match guardedZeroWidthSetEntry.run guardedZeroWidthSetContext (inputs _root_.Bool.true) state with
      | .ok (insertedOutputs, inserted) =>
        insertedOutputs.lookup "containsMember" == some (.bool _root_.Bool.true) &&
        insertedOutputs.lookup "memberCount" == some (.uint (2 ^ 64 - 1) 1) &&
        inserted.trees.lookup "members" == some (.map [(.bytes 0 [], .null)]) &&
        (match guardedZeroWidthSetEntry.run guardedZeroWidthSetContext (inputs _root_.Bool.true) inserted with
          | .ok (repeatOutputs, repeated) =>
            repeatOutputs.lookup "containsMember" == some (.bool _root_.Bool.true) &&
            repeatOutputs.lookup "memberCount" == some (.uint (2 ^ 64 - 1) 1) &&
            repeated == inserted
          | .error _ => _root_.Bool.false)
      | .error _ => _root_.Bool.false)
  | .error _ => _root_.Bool.false
