import Noctium.Frontend

open scoped Noctium
open Noctium

noctium_circuit balanceTransitionMintInputs where
  public domain : Bytes32
  public amount : UInt 64
  public recipient : Bytes32
end

noctium_circuit balanceTransitionReceiveInputs where
  public color : Bytes32
  public amount : UInt 128
end

noctium_circuit balanceTransitionInspectInputs where
  public color : Bytes32
  public isUnshielded : Bool
  public limit : UInt 128
  public enabled : Bool
  public readExact : Bool
end

noctium_contract NativeTokenBalanceTransition where
  cell recorded : UInt 128
  constructor(initial : UInt 128) where initialize recorded := initial end
  entry mint uses balanceTransitionMintInputs where
    mintUnshieldedTo(domain, amount, true, recipient) as mintedColor
    return color : Bytes32 := disclose(mintedColor)
  end
  entry acceptMint uses balanceTransitionReceiveInputs where
    receiveUnshielded(color, amount)
  end
  entry inspect uses balanceTransitionInspectInputs where
    when readExact tokenBalance(color, isUnshielded) as amount
    when enabled tokenBalanceLt(color, isUnshielded, limit) as below
    when enabled tokenBalanceGt(color, isUnshielded, limit) as above
    when readExact write recorded := amount
    return exactAmount : UInt 128 := amount
    return belowLimit : Bool := below
    return aboveLimit : Bool := above
  end
end

private def transitionContext (unshielded shielded : Nat) : EvalContext := {
  modulus := Field.modulus
  poseidon2 := fun _ _ _ => .error "unused"
  unshieldedBalances := [(List.range 32, unshielded)]
  shieldedBalances := [(List.range 32, shielded)]
}

private def transitionArgs (isUnshielded enabled readExact : _root_.Bool)
    (limit : Nat) : EvalEnv := [
  ("color", .bytes 32 (List.range 32)),
  ("isUnshielded", .bool isUnshielded),
  ("limit", .uint balanceMaximum limit),
  ("enabled", .bool enabled),
  ("readExact", .bool readExact)
]

private def inspectTransition (unshielded shielded limit : Nat)
    (isUnshielded enabled readExact : _root_.Bool) :=
  match NativeTokenBalanceTransition.entrypoints.find? (fun ep => ep.name == "inspect") with
  | some ep => ep.run (transitionContext unshielded shielded)
      (transitionArgs isUnshielded enabled readExact limit)
      {cells := [("recorded", .uint balanceMaximum 99)]}
  | none => Except.error "missing inspect entrypoint"

#guard match inspectTransition 17 23 20 Bool.true Bool.true Bool.false,
    inspectTransition 18 23 20 Bool.true Bool.true Bool.false,
    inspectTransition 20 23 20 Bool.true Bool.true Bool.false with
  | .ok (before, _), .ok (sameTruth, _), .ok (flipped, _) =>
      before == sameTruth && before == [
        ("exactAmount", .uint balanceMaximum 0),
        ("belowLimit", .bool Bool.true),
        ("aboveLimit", .bool Bool.false)
      ] && flipped == [
        ("exactAmount", .uint balanceMaximum 0),
        ("belowLimit", .bool Bool.false),
        ("aboveLimit", .bool Bool.false)
      ]
  | _, _, _ => Bool.false

#guard match inspectTransition 17 23 20 Bool.true Bool.true Bool.true,
    inspectTransition 18 23 20 Bool.true Bool.true Bool.true with
  | .ok (before, _), .ok (after, _) =>
      before != after && before.lookup "exactAmount" == some (.uint balanceMaximum 17) &&
        after.lookup "exactAmount" == some (.uint balanceMaximum 18)
  | _, _ => Bool.false
