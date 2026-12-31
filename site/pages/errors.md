# Error messages

Start with the first error in your file. In `Contract.lean:28:31`, 28 is the line and 31 is the column counting from zero. If Lean points to the next declaration or the end of the file, count one `end` for each `where`.

A [test](../../tests/owned-diagnostics.py) makes ten mistakes in the Owned contract and expects the exact message for each. They include the two messages below, a key on a cell, a repeated name and a cell set twice.

## Fix a read

In [Owned](../../docs/guide/owner.md), `supply` holds one number. Use `read supply as before` before referring to `before`. A cell has no key.

`Map 'balances' needs one key, found 0.` means the contract needs an account. Look before `=>` in the map declaration for the key type. Here, use a `Bytes32` account such as `to`, never the amount or a private key.

For a new recipient, check membership with `member balances[to] as known`, then use `when known read balances[to] as old`. A direct read refuses a missing key, as the test `another secret` of [this vault](../../tests/CompactVault/Tests.lean) shows. Test the first mint to an empty map.

## Check names and types

Use distinct names for entries and state declarations. Update callers after renaming an entry. Set each cell once in the constructor. Use `initialize supply := 0` for a cell and `insert balances[key] := value` for a map entry.

`persistentHash32 expects Bytes32, found UInt 32.` means you passed a number. Hash the private 32-byte secret and compare the result with the stored owner hash. Keep the secret out of public keys and values.

A sum of two `UInt 32` values needs up to 33 bits. Before narrowing, assert the sum is at most 4294967295. Guard each write using the same condition so preparation skips the overflowing cast. Test the maximum followed by one more token, like `supply overflow` in the [Owned tests](../../examples/Owned/Tests.lean).

## Find a failed check

If a test reports `wrong spender`, check whose secret the call supplies. `send 2 2 3 15` supplies Alice’s secret for Alice’s account. Keep the separate refusal test that supplies Bob’s secret for Alice’s account. If the refusal reports `actual: accepted`, check the assertion that compares the hash of the secret with the sender. No signature is involved.

## Open the project in VS Code

With the installed tool on your path and the Lean 4 extension (`leanprover.lean4`) available, run `noctium new Owned`. Open the whole `Owned` folder in VS Code. Keep `lean-toolchain`, the Lake files and the generated package link together. Open `Contract.lean`.

After copying the [Owned contract](../../docs/guide/owner.md), change `persistentHash32(secret)` in `mint` to `persistentHash32(amount)`. Look for the error on `amount`, then restore `secret`. If the extension fails to load the project, run `noctium check Contract.lean` from the project folder. The command checks the source even without editor diagnostics.

## Trace a private value

Read the location inside the message to find the public output or write. Follow the second location back to the private input. Keep secrets private. Release only values you intend everyone to see.
