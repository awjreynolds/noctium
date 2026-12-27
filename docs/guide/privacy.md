# Publish the total and keep the split private

A claim now has two parts. The caller supplies a base and a bonus. Each fits in eight bits. Their sum reaches 510, so give the result 16 bits. If you try eight bits, the checker reports `Expected UInt 8, found UIntRange 511`. The range excludes 511, so the largest possible sum is 510. An eight-bit result stops at 255.

```lean
import Noctium.Frontend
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
    insert balances[account] := amount
    write reserve := sub(left, amount)
  end
end
```

```sh
noctium check Contract.lean
```

`private` keeps an input out of the public input list. An `output` publishes a result. `disclose` gives permission to release the sum. Remove the wrapper and the checker refuses the output. Never add permission until you want the release.

For base 9 and bonus 3, observers learn the account, the total 12 and the reserve change. Anyone who already knows the base learns the bonus. The proof does nothing to establish who earned either part. Callers choose both.

An entry assertion such as `assert base <= 50, "base too high"` accepts a private input without `disclose`. A successful claim reveals the bound held. With a public total of 60, an observer now knows the bonus was at least 10.

[Next, prevent a second payout](checks.md)
