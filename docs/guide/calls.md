# Require another contract in the same transaction

Suppose two faucets share one list of account numbers. A separate registry records each number once. Every faucet must require a matching registration.

Read the registry first. Use `assert missing(...)` for a single absence check. Use `member ... as claimed` when you want a named Boolean. Both treat an existing zero balance as present.

Then follow account 7 through the faucet. `Bytes32` stores the registry address as 32 bytes. `claimContractCall` requires a matching call there. `callCommitment` binds the method to its arguments and results. Here `[account]` supplies 7 and `[]` expects no return values. Use a new secret number for each pair of calls so both refer to the same commitment. This number is the opening. `Native` means a number in Midnight’s arithmetic field.

Keep `Contract.lean` unchanged. Save this extension as `Registered.lean` beside it. Check the new file on its own.

```lean
import Noctium.Frontend
open scoped Noctium

noctium_circuit registration where
  private number : UInt 8
end

noctium_contract Registry where
  map taken : UInt 8 => Bool
  entry register uses registration arguments [number] where
    assert missing(taken[disclose(number)]), "already registered"
    insert taken[disclose(number)] := true
  end
end

noctium_circuit request where
  public account : UInt 8
  private opening : Native
  private base : UInt 8
  private bonus : UInt 8
  output amount : UInt 16 := disclose(add(base, bonus))
end

noctium_contract Token where
  cell reserve : UInt 16
  map balances : UInt 8 => UInt 16
  sealed cell registry : Bytes32
  constructor(address : Bytes32) where
    initialize registry := address
    initialize reserve := 100
  end
  entry claim uses request where
    read reserve as left
    assert amount > 0, "empty claim"
    assert amount <= left, "reserve too low"
    member balances[account] as claimed
    assert eq(claimed, false), "already claimed"
    read registry as target
    claimContractCall(target,
      disclose(callCommitment(Registry, "register", opening, [account], [])))
    insert balances[account] := amount
    when amount <= left write reserve := sub(left, amount)
  end
end
```

```sh
noctium check Registered.lean
```

Expect two circuits and two contracts. At deployment the faucet takes the registry’s 32-byte address. `sealed` prevents later changes.

This command checks the source only. `Tests.lean` still imports the single faucet. No paired transaction runs here. Both looking up the number and storing the number reveal the key. Each needs its own disclosure.

The app must include both calls in one transaction. The claim requires a match at the stored address. No code here sends the other call. Anyone who calls the registry alone might block another user. A real registry needs an authorization rule.

[Next, deploy on a disposable node](localnet.md)
