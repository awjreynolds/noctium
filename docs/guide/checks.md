# Refuse invalid claims

An `assert` needs a true or false condition. A false condition refuses the call and leaves public state unchanged. Put checks before writes. Use `assert missing(balances[account]), "already claimed"` to refuse a second claim. In Solidity, a failed `require` stops execution. Here, the compiled circuit also prepares the value for the write. With 88 left and a request for 89, an unconditional subtraction would need a negative unsigned number. `when` skips the write. The circuit still has rows for the subtraction, and they work on a harmless value when the condition is false. The assertion still refuses the claim with “reserve too low”.

Without the guard, the source tests pass and replay reports “test six claims, step 4: call 4 Token.claim: preparation failed: operation 16 push: unsigned subtraction underflow. Guard the write with `when amount <= left`.” Restore the guard before `write reserve`. The source checker alone won’t catch this case.

```lean
import Noctium
open scoped Noctium

noctium_circuit request where
  public account : UInt 8
  private base : UInt 8
  private bonus : UInt 8
  output amount : UInt 16 := disclose(add(base, bonus))
end

noctium_contract Token where
  cell reserve : UInt 16
  map balances : UInt 8 => UInt 16
  constructor() where
    initialize reserve := 100
  end
  entry claim uses request where
    read reserve as left
    assert amount > 0, "empty claim"
    assert amount <= left, "reserve too low"
    assert missing(balances[account]), "already claimed"
    insert balances[account] := amount
    when amount <= left write reserve := sub(left, amount)
  end
end
```

```sh
noctium check Contract.lean
```

Save a copy for review before adding a theorem on page 6. Compile once to a new or empty directory.

```sh
cp Contract.lean TokenForReview.lean
noctium compile Contract.lean --output build/token-guide
```

Look for `noctium.json` in `build/token-guide`. This manifest lists the generated files. A circuit relation describes valid inputs and outputs. The native entrypoint file describes which ledger reads and writes the operation allows. State metadata describes storage. Choose a fresh output directory if you compile again.

Now each accepted claim moves a positive amount from the reserve to a new balance. The last 12 tokens are available for a claim of exactly 12. A larger request fails before subtraction. One person still has access to many account numbers.

[Next, test the boundaries](testing.md)
