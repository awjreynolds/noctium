import Noctium.Frontend

open scoped Noctium
open Noctium

noctium_circuit zeroWidthSetInput where
  public memberValue : Bytes 0
end

noctium_contract ZeroWidthSet where
  set members : Bytes 0

  entry readMember uses zeroWidthSetInput where
    member members[memberValue] as present
    size members as count
    return containsMember : Bool := present
    return memberCount : UInt 64 := count
  end

  entry addMember uses zeroWidthSetInput where
    insert members[memberValue]
    member members[memberValue] as present
    size members as count
    return containsMember : Bool := present
    return memberCount : UInt 64 := count
  end

  entry deleteMember uses zeroWidthSetInput where
    remove members[memberValue]
    member members[memberValue] as present
    size members as count
    return containsMember : Bool := present
    return memberCount : UInt 64 := count
  end
end

private def zeroWidthSetEntry (name : String) : Entrypoint :=
  (ZeroWidthSet.entrypoints.find? (·.name == name)).getD
    {name := "missing", circuit := {name := "missing"}}

private def zeroWidthSetContext : EvalContext := {
  modulus := Field.modulus
  poseidon2 := fun _ _ _ => .error "unused by zero-width Set fixture"
}

#guard (zeroWidthSetEntry "addMember").effects.any (fun effect => match effect with
  | .setInsert "members" _ => _root_.Bool.true
  | _ => _root_.Bool.false)

#guard (zeroWidthSetEntry "deleteMember").effects.any (fun effect => match effect with
  | .removePath "members" _ => _root_.Bool.true
  | _ => _root_.Bool.false)

#guard match (zeroWidthSetEntry "addMember").run zeroWidthSetContext
    [("memberValue", .bytes 0 [])] {trees := [("members", .map [])]} with
  | .ok (outputs, state) =>
      outputs.lookup "containsMember" == some (.bool _root_.Bool.true) &&
      outputs.lookup "memberCount" == some (.uint (2 ^ 64 - 1) 1) &&
      state.trees.lookup "members" == some (.map [(.bytes 0 [], .null)])
  | .error _ => _root_.Bool.false
