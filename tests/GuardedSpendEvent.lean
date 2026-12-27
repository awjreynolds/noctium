import Noctium.Frontend

open scoped Noctium

noctium_circuit spendEventInputs where
  public active : Bool
  public isUser : Bool
  public userKey : Bytes 32
  public contractAddress : Bytes 32
  public domain : Bytes 32
  public token : Bytes 32
  public amount : UInt 128
end

noctium_contract GuardedSpendEvent where
  entry logGuardedSpend uses spendEventInputs where
    when active emitEvent(UnshieldedSpend,
      isUser := isUser, userKey := userKey, contractAddress := contractAddress,
      domainSep := domain, tokenType := token, amount := amount)
  end
end

/-- error: unknown field 'domainSep' for event 'UnshieldedBurn' -/
#guard_msgs in
noctium_contract InvalidBurnEvent where
  entry invalid uses spendEventInputs where
    emitEvent(UnshieldedBurn,
      isUser := isUser, userKey := userKey, contractAddress := contractAddress,
      domainSep := domain, tokenType := token, amount := amount)
  end
end

private def spendPayload : Noctium.Effect → Option (List Nat)
  | .emitEvent .unshieldedSpend payload =>
    let ctx : Noctium.EvalContext := {
      modulus := Noctium.Field.modulus
      poseidon2 := fun _ _ _ => .error "unexpected hash"}
    (payload.eval ctx [("isUser", .bool Bool.true), ("userKey", .bytes 32 (List.replicate 32 2)),
      ("contractAddress", .bytes 32 (List.replicate 32 3)), ("domain", .bytes 32 (List.replicate 32 4)),
      ("token", .bytes 32 (List.replicate 32 5)), ("amount", .uint (2 ^ 128 - 1) 0x0706)]).toOption
  | _ => none

#guard (GuardedSpendEvent.entrypoints.flatMap (·.effects)).map spendPayload ==
  [some ([1] ++ [2, 3, 4, 5].flatMap (List.replicate 32) ++ [6, 7] ++ List.replicate 14 0)]

/-- error: duplicate event field 'nullifier' -/
#guard_msgs in
noctium_contract DuplicateEventField where
  entry log uses spendEventInputs where
    emitEvent(ShieldedSpend, nullifier := token, nullifier := domain)
  end
end

/-- error: missing event field 'nullifier' -/
#guard_msgs in
noctium_contract MissingEventField where
  entry log uses spendEventInputs where
    emitEvent(ShieldedSpend)
  end
end

/-- error: unknown standard event -/
#guard_msgs in
noctium_contract UnknownEventKind where
  entry log uses spendEventInputs where
    emitEvent(Spend)
  end
end
