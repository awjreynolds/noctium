# Refuse invalid claims

An `assert` needs a true or false condition. A false condition refuses the call and leaves public state unchanged. Use `assert missing(balances[account]), "already claimed"` to refuse a second claim.

## Write each check once

Put an `assert` above the lines that need it. The contract below has `assert amount <= left` and then `write reserve := left - amount`, without a second condition.

**The first false condition refuses the call and gives the text, also when a subtraction, a cast to a smaller type or a read below it fails too. If every condition holds and such a line still fails, that line stops the call.**

With 88 left and a request for 89, the circuit refuses the claim with “reserve too low”. The circuit also checks each subtraction and each cast itself, so a changed client can’t skip them. To let the test ask the circuit, `noctium test` works on with zero in place of the value that doesn’t exist. It does so only for a call that the source has already refused. A real client stops at once.

- The place of the `assert` decides the text. If the subtraction stands above the check, `noctium test` reports “Subtraction below zero. Write 'assert b <= a' above a - b.”
- To refuse an unknown account, write `member balances[account] as known`, then `assert known, "unknown account"`, then a plain `read`. To start at zero instead, write [`when known read`](state.md).
- Some lines still stop the test before the circuit, even below a false `assert`: the head of an empty list, a `decrement` below zero, the inverse of zero, a point that is not on its curve, an insert under `assert missing(...)` for a key that is already there, and `requireContractCaller` with another caller. The test names the operation and the reason. Put these checks first or use `when`.
- The circuit computes the condition of a `read` before it checks any `assert`. With `assert amount <= a, "limit"` and then `when a - amount > 5 read share as b`, a refused call stops the test at the subtraction. Write the condition without a subtraction or a cast: `when a > add(amount, 5) read share as b`.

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

## Check for conflicting rules

`noctium check` does not establish whether any call passes all the assertions. Try adding `assert amount == 0, "zero only"` immediately after `assert amount > 0, "empty claim"`. Both lines pass the source check. Together they refuse every claim.

Run `noctium test` with the [six claims](testing.md). The first call expects success and reports `unexpected refusal: zero only (expected acceptance)`. Remove the extra assertion and rerun the test. Keep at least one successful call for each entry alongside your refusal tests.

[Next, test the boundaries](testing.md)
