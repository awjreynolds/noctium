import Noctium.Compiler

open scoped Noctium
open Noctium

noctium_circuit numberedInput where
  public x : UInt 8
end

noctium_contract NumberedMembers where
  numberedSet members : UInt 8
  entry exercise uses numberedInput where
    reset members
    isEmpty members as blank
    insert members[x]
    insert members[x]
    insert members[8] keepingNumber
    insert members[9] keepingNumber
    insert members[x] keepingNumber
    read members as next
    read members[x] as first
    read members[8] as second
    read members[9] as third
    member members[x] as present
    size members as count
    counterLessThan members against 9 as below
    increment members by 4
    read members as raised
    decrement members by 1
    read members as reduced
    raise members to 12
    read members as high
    lower members to 9
    remove members[x]
    member members[x] as after
    read members as finalValue
    return empty : Bool := blank
    return counterValue : UInt 64 := next
    return original : UInt 64 := first
    return roundA : UInt 64 := second
    return roundB : UInt 64 := third
    return included : Bool := present
    return sizeResult : UInt 64 := count
    return less : Bool := below
    return added : UInt 64 := raised
    return subtracted : UInt 64 := reduced
    return maximum : UInt 64 := high
    return removed : Bool := after
    return result : UInt 64 := finalValue
  end
end

#guard (NumberedMembers.validate Capabilities.source).isOk

/-- keepingNumber requires a NumberedSet -/
#guard_msgs (substring := true) in
noctium_contract OrdinaryMembers where
  set members : UInt 8
  entry wrong uses numberedInput where
    insert members[x] keepingNumber
  end
end

noctium_uint_type Age := UInt 8

noctium_circuit agedInput where
  public age : Age
end

set_option hygiene false in
local macro "aged_members " name:ident " where " steps:nlstatement* " done" : command => `(
  noctium_contract $name where
    numberedSet members : UInt 8
    entry use uses agedInput where
      $steps*
    end
  end)

/-- nominal UInt values require an explicit cast and must match the target type -/
#guard_msgs (substring := true) in
aged_members AgedInsert where insert members[age] done

/-- nominal UInt values require an explicit cast and must match the target type -/
#guard_msgs (substring := true) in
aged_members AgedRead where read members[age] as number done

/-- nominal UInt values require an explicit cast and must match the target type -/
#guard_msgs (substring := true) in
aged_members AgedMember where member members[age] as present done

/-- nominal UInt values require an explicit cast and must match the target type -/
#guard_msgs (substring := true) in
aged_members AgedRemove where remove members[age] done

aged_members CastAge where
  insert members[cast(UInt 8, age)]
  read members[cast(UInt 8, age)] as number
  member members[cast(UInt 8, age)] as present
  remove members[cast(UInt 8, age)] done

run_cmd do
  let [ep] := NumberedMembers.entrypoints | throwError "expected exercise"
  let ctx : EvalContext := {modulus := Field.modulus, poseidon2 := fun _ _ _ => .error "unused"}
  let u := fun n => Value.uint (2 ^ 64 - 1) n
  let root := LedgerValue.map [(.uint 255 0, .scalar (u 17)), (.uint 255 1, .map [])]
  let result := ep.run ctx [("x", .uint 255 7)] {trees := [("members", root)]}
  match result with
  | .error message => throwError "{message}"
  | .ok (values, _) =>
    unless values.map Prod.snd == [.bool Bool.true, u 1, u 0, u 1, u 1, .bool Bool.true, u 3,
        .bool Bool.true, u 5, u 4, u 12, .bool Bool.false, u 9] do throwError "wrong NumberedSet result"
  let hidden := {ep with circuit := {ep.circuit with inputs := ep.circuit.inputs.map fun input =>
    {input with visibility := .private}}}
  let .error diagnostic := Disclosure.entrypoint hidden | throwError "accepted a private key"
  unless diagnostic.message.contains "undisclosed private parameter 'x'" do throwError "{diagnostic.message}"
