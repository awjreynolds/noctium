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

`private` keeps an input out of the public input list. An `output` gives the entry a result. Here the map write publishes the sum. `disclose` gives permission to release the sum. Remove the wrapper and the checker refuses the output. Never add permission until you want the release.

For base 9 and bonus 3, observers learn the account, the total 12 and the reserve change. Anyone who already knows the base learns the bonus. The proof does nothing to establish who earned either part. Callers choose both.

An entry assertion such as `assert base <= 50, "base too high"` accepts a private input without `disclose`. A successful claim reveals the bound held. With a public total of 60, an observer now knows the bonus was at least 10.

Run `noctium check --public` in the project directory to list every entry in `Contract.lean`. Add an entry name to focus on one call. Use the qualified name, such as `Token.claim`, if two contracts share an entry name.

Read the lines in call order. Each shows a source location and the statement behind the observation. The list shows source expressions, never witness or ledger values. For example, the line for `insert balances[account] := amount` names both private inputs because `amount` depends on `base` and `bonus`. Observers see whether a conditional read, write or event happened. Success reveals each assertion held when reached. If a private `wide` fits a cast to `UInt 8`, observers learn `wide <= 255`. For unsigned `sub(limit, wide)`, success implies `wide <= limit`. Success also shows a private index was in range, an inverted value was nonzero and a decoded value was well formed. The list does not spell out those conditions. If the tool finds a private input in the circuit constraints without a matching source condition, look for “condition not located”.

“Depends on” means the contract computed the result from an input. The label alone does not tell you whether an observer can read the input. A direct write exposes the value. A hash exposes the digest.

A read after a write includes the private inputs behind the write. For collections the list includes possible dependencies from earlier writes to other keys. Source locations outside the checked file lack a statement excerpt.

The contract, entry name and salted call commitment are public. The ledger stores a commitment to the arguments selected by `arguments [...]` and to the returned fields. The application receives the return values. An observer sees the commitment. A successful comparison with a public cell might still reveal a private argument.

A result used only in a return contributes to the commitment. An unused result publishes no value. The report lists directly published circuit outputs under `publicValues.outputs` and records expressions such as sums at the ledger operation.

An unsalted hash of an eight-bit vote offers only 256 guesses. An observer who knows the other inputs might try each choice and compare hashes. The call commitment uses a fresh opening.

A voting contract might publish a total after each vote. Subtracting the previous total reveals the choice even if the ballot stays private.

The list covers successful entries. Deployment also exposes initial ledger state, including constructor writes. A refusal before submission sends nothing to the chain. A transaction finalized with a later failure still leaves a public record. This list excludes both deployment and failed calls.

This list does not cover what two calls together reveal, what the person making the proof sees, or time and sender.

[Next, prevent a second payout](checks.md)
