# Publish the total and see what it reveals

A claim now has two parts. The caller supplies a base and a bonus. Each fits in eight bits. Their sum reaches 510, so give the result 16 bits. If you try eight bits, the checker reports `Expected UInt 8, found UIntRange 511`. The range excludes 511, so the largest possible sum is 510. An eight-bit result stops at 255.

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
    insert balances[account] := amount
    write reserve := sub(left, amount)
  end
end
```

```sh
noctium check Contract.lean --public claim
```

`private` keeps an input out of the public input list. An `output` publishes a result. `disclose` gives permission to release the sum. Remove the wrapper and the checker refuses the output. Never add permission until you want the release.

For base 9 and bonus 3, observers learn the account, the total 12 and the reserve change. Anyone who already knows the base learns the bonus. The proof does nothing to establish who earned either part. Callers choose both.

An entry assertion such as `assert base <= 50, "base too high"` accepts a private input without `disclose`. A successful claim reveals the bound held. With a public total of 60, an observer now knows the bonus was at least 10.

Run `noctium check --public` in the project directory to list every entry in `Contract.lean`. Add an entry name to focus on one call. Use the qualified name, such as `Token.claim`, if two contracts share an entry name.

Read the lines in call order. Each shows a source location and the statement behind the observation. The list shows source expressions, never witness or ledger values. For example, the line for `insert balances[account] := amount` names both private inputs because `amount` depends on `base` and `bonus`. A guard tells you when a read or write happens. A successful call also tells observers which assertions held under their guards.

The ledger stores a commitment to the arguments selected by `arguments [...]` and to the returned fields. The application receives the return values. An observer sees the commitment. A successful comparison with a public cell might still reveal a private argument.

A voting contract might publish a total after each vote. Subtracting the previous total reveals the choice even if the ballot stays private.

This list does not cover what two calls together reveal, what the person making the proof sees, or time and sender.

[Next, prevent a second payout](checks.md)
