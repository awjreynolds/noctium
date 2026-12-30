# Refuse invalid claims

An `assert` needs a true or false condition. A false condition refuses the call and leaves public state unchanged. Use `assert missing(balances[account]), "already claimed"` to refuse a second claim.

## One check protects the lines below it

Write a check once, above the lines that need it. The contract below has `assert amount <= left` and then `write reserve := left - amount`, without a second condition.

**An `assert b <= x` or `assert b < x` covers every subtraction `y - b` below it: when the condition is false, the subtraction gives a harmless value and the circuit refuses the call by that `assert`.**

With 88 left and a request for 89, the circuit refuses the claim with “reserve too low”. The refusal is in the circuit, so a changed client can’t skip it.

- Only the amount that is taken away counts. `assert amount <= held` covers `held - amount` and also `total - amount`. If `total` is too small although the condition is true, the call still stops.
- `a >= b` and `a > b` say the same from the other side. The two conditions of `andThen(a, b)` or `and(a, b)` count one by one. A cast around the amount makes no difference.
- An `assert` below the subtraction covers nothing. Neither does an `assert` under `when` or inside `if`.
- A value that you read again is another value. Check the new one.
- A condition on a private input that stays private covers only a subtraction inside `disclose(...)` or in a later `assert`.
- The rule is for `UInt` subtraction in an entry. It does not cover a cast to a smaller type or `decrement`.

A subtraction without such a check stops the call before the circuit runs. Move the `assert` below `write reserve` and `noctium test` reports “Subtraction below zero. Write 'assert b <= a' above a - b.”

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
    write reserve := left - amount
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

Now each accepted claim moves a positive amount from the reserve to a new balance. The last 12 tokens are available for a claim of exactly 12. A larger request is refused. One person still has access to many account numbers.

[Next, test the boundaries](testing.md)
