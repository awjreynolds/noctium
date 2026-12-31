# Give each account a balance

A map stores one value per key. In `UInt 8 => UInt 16`, the key is an account number from 0 through 255. The value is a balance. The map starts empty. Replace `Contract.lean` and check again.

```lean
import Noctium
open scoped Noctium

noctium_circuit request where
  public account : UInt 8
  public amount : UInt 16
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
    write reserve := left - amount
  end
end
```

```sh
noctium check Contract.lean
```

`balances[7]` selects account 7. After account 7 claims 12, the balance is 12 and the reserve is 88. A missing key differs from a stored zero. Unlike a Solidity mapping, `read balances[account] as old` refuses a missing key.

For a first deposit, write `member balances[account] as known`, then `when known read balances[account] as old` on the next line. If the key is missing, `old` is zero and `known` is false. A stored zero gives the same number with `known` true.

Here anyone names any account. For an account that only the holder of a secret can spend from, see [an owner and a transfer](owner.md).

Find the bug before moving on. A second claim of 5 for account 7 replaces 12 with 5 and drops the reserve to 83. We lost 12 tokens. We’ll refuse repeat claims after deciding what to publish.

[Next, split the amount](privacy.md)
