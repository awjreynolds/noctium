import Noctium.Frontend

open scoped Noctium
open Noctium

noctium_circuit taggedAccumulationInputs where
  public color : Bytes32
  public amount : UInt 128
  public second : UInt 128
  public other : UInt 128
  public isUnshielded : Bool
  public addSecond : Bool
  public addOther : Bool
end

noctium_circuit taggedAccumulationSettleInputs where
  public domain : Bytes32
  public wrongAmount : Bool
end

noctium_contract NativeTaggedAccumulation where
  entry inputsOnly uses taggedAccumulationInputs where
    incUnshieldedInputs(color, amount, isUnshielded)
    when addSecond incUnshieldedInputs(color, second, isUnshielded)
    when addOther incUnshieldedInputs(color, other, boolXor(isUnshielded, true))
  end
  entry outputsOnly uses taggedAccumulationInputs where
    incUnshieldedOutputs(color, amount, isUnshielded)
    when addSecond incUnshieldedOutputs(color, second, isUnshielded)
    when addOther incUnshieldedOutputs(color, other, boolXor(isUnshielded, true))
  end
  entry settle uses taggedAccumulationSettleInputs where
    readSelf as own
    mintUnshielded(domain, 17)
    mintShielded(domain, 23)
    incUnshieldedOutputs(persistentHashVector32([
      bytes32("midnight:derive_token"), domain, own]), 3, true)
    incUnshieldedOutputs(persistentHashVector32([
      bytes32("midnight:derive_token"), domain, own]), 4, true)
    claimUnshieldedCoinSpend(persistentHashVector32([
      bytes32("midnight:derive_token"), domain, own]), 24, true, true, own)
    incUnshieldedInputs(persistentHashVector32([
      bytes32("midnight:derive_token"), domain, own]), 24, true)
    incUnshieldedOutputs(persistentHashVector32([
      bytes32("midnight:derive_token"), domain, own]), 2, false)
    incUnshieldedOutputs(persistentHashVector32([
      bytes32("midnight:derive_token"), domain, own]), 5, false)
    claimUnshieldedCoinSpend(persistentHashVector32([
      bytes32("midnight:derive_token"), domain, own]), 30, false, true, own)
    when wrongAmount incUnshieldedInputs(persistentHashVector32([
      bytes32("midnight:derive_token"), domain, own]), 31, false)
    when boolXor(wrongAmount, true) incUnshieldedInputs(persistentHashVector32([
      bytes32("midnight:derive_token"), domain, own]), 30, false)
  end
end

private def accumulationContext : EvalContext := {
  modulus := Field.modulus
  poseidon2 := fun _ _ _ => .error "unused"
}

private def accumulationArgs (amount second other : Nat)
    (isUnshielded addSecond addOther : _root_.Bool) : EvalEnv := [
  ("color", .bytes 32 (List.range 32)),
  ("amount", .uint balanceMaximum amount),
  ("second", .uint balanceMaximum second),
  ("other", .uint balanceMaximum other),
  ("isUnshielded", .bool isUnshielded),
  ("addSecond", .bool addSecond),
  ("addOther", .bool addOther)
]

private def runAccumulation (name : String) (amount second other : Nat)
    (isUnshielded addSecond addOther : _root_.Bool) : Except String LedgerState := do
  let some operation := NativeTaggedAccumulation.entrypoints.find?
      (fun (candidate : Entrypoint) => candidate.name == name)
    | throw "missing accumulation entrypoint"
  let (_, state) ← operation.run accumulationContext
    (accumulationArgs amount second other isUnshielded addSecond addOther) {}
  pure state

private def accumulationKey (isUnshielded : _root_.Bool) : TokenEffectKey := {
  color := List.range 32
  isUnshielded := isUnshielded
}

#guard match runAccumulation "inputsOnly" 17 5 3 Bool.true Bool.true Bool.true with
  | .ok state => state.unshieldedInputs.lookup (accumulationKey Bool.true) == some 22 &&
      state.unshieldedInputs.lookup (accumulationKey Bool.false) == some 3 &&
      state.unshieldedOutputs.isEmpty
  | .error _ => Bool.false

#guard match runAccumulation "outputsOnly" 17 5 3 Bool.false Bool.true Bool.true with
  | .ok state => state.unshieldedOutputs.lookup (accumulationKey Bool.false) == some 22 &&
      state.unshieldedOutputs.lookup (accumulationKey Bool.true) == some 3 &&
      state.unshieldedInputs.isEmpty
  | .error _ => Bool.false

#guard match runAccumulation "inputsOnly" 17 (2 ^ 128 - 1) 0
    Bool.true Bool.false Bool.false with
  | .ok state => state.unshieldedInputs.lookup (accumulationKey Bool.true) == some 17 &&
      state.unshieldedOutputs.isEmpty
  | .error _ => Bool.false

#guard match runAccumulation "outputsOnly" (2 ^ 128 - 1) 0 0
    Bool.true Bool.false Bool.false with
  | .ok state => state.unshieldedOutputs.lookup (accumulationKey Bool.true) == some (2 ^ 128 - 1)
  | .error _ => Bool.false

#guard match runAccumulation "outputsOnly" 0 0 0 Bool.true Bool.false Bool.false with
  | .ok state => state.unshieldedOutputs.lookup (accumulationKey Bool.true) == some 0 &&
      state.unshieldedInputs.isEmpty
  | .error _ => Bool.false

#guard match runAccumulation "inputsOnly" (2 ^ 64 - 1) 1 0
    Bool.true Bool.true Bool.false with
  | .error message => message.contains "native UInt64 sum"
  | .ok _ => Bool.false

#guard match runAccumulation "outputsOnly" (2 ^ 64 - 1) 1 0
    Bool.true Bool.true Bool.false with
  | .error message => message.contains "native UInt64 sum"
  | .ok _ => Bool.false
