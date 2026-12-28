import Noctium.Backend.Zkir
import Noctium.Frontend

open scoped Noctium
open Noctium

noctium_circuit twoCheckpointInputs where
  public firstEnabled : Bool
  public secondEnabled : Bool
end

noctium_contract GuardedTwoCheckpoints where
  cell firstMark : Native
  cell middleMark : Native
  cell lastMark : Native
  entry apply uses twoCheckpointInputs where
    write firstMark := 1
    when firstEnabled checkpoint
    write middleMark := 2
    when secondEnabled checkpoint
    write lastMark := 3
    read lastMark as result
    return current : Native := result
  end
end

#guard
  let context : EvalContext := {modulus := Field.modulus, poseidon2 := fun _ _ _ => .error "unused"}
  let state : LedgerState := {cells := [
    ("firstMark", .native 0), ("middleMark", .native 0), ("lastMark", .native 0)]}
  match GuardedTwoCheckpoints.entrypoints with
  | [ep] =>
      [Bool.false, Bool.true].all fun firstEnabled =>
        [Bool.false, Bool.true].all fun secondEnabled =>
          match ep.run context [
            ("firstEnabled", .bool firstEnabled),
            ("secondEnabled", .bool secondEnabled)] state with
          | .ok (outputs, after) =>
              outputs == [("current", .native 3)] &&
                after.cells.lookup "firstMark" == some (.native 1) &&
                after.cells.lookup "middleMark" == some (.native 2) &&
                after.cells.lookup "lastMark" == some (.native 3)
          | .error _ => Bool.false
  | _ => Bool.false

#guard match GuardedTwoCheckpoints.entrypoints with
  | [entrypoint] =>
      (Backend.Native.expectedEntrypoint GuardedTwoCheckpoints.state entrypoint).isOk &&
        (Backend.Zkir.lowerEntrypoint GuardedTwoCheckpoints.state entrypoint).isOk
  | _ => Bool.false
