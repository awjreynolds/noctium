import Noctium.Frontend
import Noctium.Backend.Impact
import Noctium.Backend.Zkir

open scoped Noctium
open Noctium

noctium_circuit counterResetInputs where
  private owner : Bytes32
  private spender : Bytes32
  public enabled : Bool
end

noctium_contract CounterResetIncrement where
  counter total
  tree epochs : Bytes32 => Bytes32 => Counter

  entry resetThenIncrease uses counterResetInputs where
    when enabled reset epochs[disclose(owner)][disclose(spender)]
    increment epochs[disclose(owner)][disclose(spender)] by 1
    read total as totalAfter
    read epochs[disclose(owner)][disclose(spender)] as selectedAfter
    return totalValue : UInt 64 := totalAfter
    return epochValue : UInt 64 := selectedAfter
  end
end

private def resetIncrementEntry : Entrypoint :=
  match CounterResetIncrement.entrypoints.find? (·.name == "resetThenIncrease") with
  | some found => found
  | none => {name := "missing", circuit := {name := "missing"}}

#guard match Backend.Impact.lower CounterResetIncrement.state resetIncrementEntry with
  | .ok _ => Bool.true
  | .error _ => Bool.false

#guard match Backend.Zkir.lowerEntrypoint CounterResetIncrement.state resetIncrementEntry with
  | .ok _ => Bool.true
  | .error _ => Bool.false

private def resetIncrementContext : EvalContext := {
  modulus := Field.modulus
  poseidon2 := fun _ _ _ => .error "unused by this fixture"
}

private def resetIncrementState : LedgerState := {
  trees := [
    ("total", .scalar (.uint (2 ^ 64 - 1) 10)),
    ("epochs", .map [
      (.bytes 32 (List.replicate 32 4), .map [
        (.bytes 32 (List.replicate 32 7), .scalar (.uint (2 ^ 64 - 1) (2 ^ 64 - 1))),
        (.bytes 32 (List.replicate 32 9), .scalar (.uint (2 ^ 64 - 1) 9))
      ])
    ])
  ]
}

private def resetIncrementInputs (owner : Nat) (enabled : _root_.Bool) :
    List (String × Value) :=
  [ ("owner", .bytes 32 (List.replicate 32 owner))
  , ("spender", .bytes 32 (List.replicate 32 7))
  , ("enabled", .bool enabled)
  ]

#guard match Entrypoint.run resetIncrementContext resetIncrementEntry
    (resetIncrementInputs 4 Bool.true) resetIncrementState with
  | .ok (outputs, state) =>
      outputs.lookup "totalValue" == some (.uint (2 ^ 64 - 1) 10) &&
      outputs.lookup "epochValue" == some (.uint (2 ^ 64 - 1) 1) &&
      state.trees.lookup "total" == resetIncrementState.trees.lookup "total" &&
      state.trees.lookup "epochs" == some (.map [
        (.bytes 32 (List.replicate 32 4), .map [
          (.bytes 32 (List.replicate 32 7), .scalar (.uint (2 ^ 64 - 1) 1)),
          (.bytes 32 (List.replicate 32 9), .scalar (.uint (2 ^ 64 - 1) 9))
        ])
      ])
  | .error _ => Bool.false

#guard match Entrypoint.run resetIncrementContext resetIncrementEntry
    (resetIncrementInputs 4 Bool.false) resetIncrementState with
  | .error _ => Bool.true
  | .ok _ => Bool.false

#guard match Entrypoint.run resetIncrementContext resetIncrementEntry
    (resetIncrementInputs 8 Bool.true) resetIncrementState with
  | .error _ => Bool.true
  | .ok _ => Bool.false
