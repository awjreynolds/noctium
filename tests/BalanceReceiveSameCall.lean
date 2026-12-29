import Noctium.Frontend

open scoped Noctium
open Noctium

noctium_circuit balanceReceiveSameCallInputs where
  public color : Bytes32
  public enabled : Bool
  public expected : UInt 128
end

noctium_contract BalanceReceiveSameCall where
  entry inspect uses balanceReceiveSameCallInputs where
    tokenBalance(color, true) as starting
    when enabled receiveUnshielded(color, 7)
    tokenBalance(color, true) as afterReceive
    assert eq(afterReceive, expected), "afterReceive does not match expected"
    return before : UInt 128 := starting
    return after : UInt 128 := afterReceive
  end
end

#guard match BalanceReceiveSameCall.entrypoints with
  | [selected] =>
    match selected.effects, selected.effectGuards, selected.returns with
    | [.readTokenBalance "starting" _ _ .exact, .incUnshieldedInputs ..,
       .readTokenBalance "afterReceive" _ _ .exact, .require _],
      [none, some (.ref "enabled"), none, none],
      [{name := "before", value := .ref "starting", ..},
       {name := "after", value := .ref "afterReceive", ..}] => Bool.true
    | _, _, _ => Bool.false
  | _ => Bool.false

private def balanceReceiveArgs (enabled : _root_.Bool) (expected : Nat) : EvalEnv := [
  ("color", .bytes 32 (List.range 32)),
  ("enabled", .bool enabled),
  ("expected", .uint balanceMaximum expected)
]

private def runBalanceReceive (starting : Option Nat) (enabled : _root_.Bool)
    (expected : Nat) :=
  let context : EvalContext := {
    modulus := Field.modulus
    poseidon2 := fun _ _ _ => .error "unused"
    unshieldedBalances := starting.toList.map (fun amount => (List.range 32, amount))
  }
  match BalanceReceiveSameCall.entrypoints with
  | [selected] => selected.run context (balanceReceiveArgs enabled expected) {}
  | _ => Except.error "missing balance-receive entrypoint"

#guard match runBalanceReceive (some 17) Bool.false 17,
    runBalanceReceive (some 17) Bool.true 17,
    runBalanceReceive none Bool.true 0 with
  | .ok (inactive, _), .ok (active, _), .ok (missing, _) =>
      inactive == [("before", .uint balanceMaximum 17), ("after", .uint balanceMaximum 17)] &&
      active == inactive &&
      missing == [("before", .uint balanceMaximum 0), ("after", .uint balanceMaximum 0)]
  | _, _, _ => Bool.false

#guard match runBalanceReceive (some 17) Bool.true 24 with
  | .error _ => Bool.true
  | .ok _ => Bool.false
