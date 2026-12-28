# Owned diagnostic review

Baseline commit `12e58ff80`, Lean 4.35.0. Each case starts from the unchanged [Owned example](../../examples/Owned). Apply the first matching edit only. The output below comes directly from Lean, without CLI hints. Line numbers refer to the edited file.

Compile `Contract.lean` to `Contract.olean` in a fresh directory with the built Noctium library and the directory on `LEAN_PATH`. For accepted changes, run the example tests with the [Owned test runner](../../tests/owned.sh). For case 21, run Lean on `Proof.lean`. The unmodified contract, tests and proof pass.

In edits, `\n` denotes a line break. Each rating covers the relevant line, a contract-level explanation and a concrete next step, in order. A test runner location alone earns no line credit. The [frontend tests](../../tests/owned-diagnostics.py) check the new wording and position for cases 1 to 10. The [test runner](../../tests/owned.sh) covers 11 and 18 to 20. For tied ratings I prioritized mistakes without existing CLI help. The private read and cast failures share a generic message. The new hints use the public operation at the reported location, never the private input or evaluator text. Lean itself reports open proof goals. In case 14, disclosing a secret is the wrong repair. Use the public account key.

## 1. Index a cell like a map

Yes / Yes / No. Contract.lean. Replace `read supply as before` with `read supply[to] as before`.

```text
Contract.lean:27:9: error: cell reads do not accept a key path
```

## 2. Read a map without a key

Yes / Yes / No. Contract.lean. Replace `read balances[sender] as held` with `read balances as held`.

```text
Contract.lean:38:9: error: map reads require exactly one key
```

## 3. Check membership without a key

Yes / Yes / No. Contract.lean. Replace `member balances[to] as known` with `member balances as known`.

```text
Contract.lean:30:11: error: map membership requires exactly one key
```

## 4. Initialize a map like a cell

Yes / Yes / No. Contract.lean. Replace `initialize supply := 0` with `initialize balances := 0`.

```text
Contract.lean:23:15: error: constructor initializers must target cells
```

## 5. Misspell the constructor destination

Yes / Yes / No. Contract.lean. Replace `initialize supply := 0` with `initialize suply := 0`.

```text
Contract.lean:23:15: error: constructor initializes unknown state 'suply'
```

## 6. Declare supply twice

Yes / Yes / No. Contract.lean. Replace `cell supply : UInt 32` with `cell supply : UInt 32\n  cell supply : UInt 32`.

```text
Contract.lean:20:7: error: duplicate Noctium state
```

## 7. Reuse the mint entry name

Yes / Yes / No. Contract.lean. Replace `entry transfer uses` with `entry mint uses`.

```text
Contract.lean:35:8: error: duplicate Noctium entrypoint
```

## 8. Set the initial supply twice

Yes / Yes / No. Contract.lean. Replace `initialize supply := 0` with `initialize supply := 0\n    initialize supply := 1`.

```text
Contract.lean:24:4: error: duplicate constructor initializer for 'supply'
```

## 9. Hash a number

Yes / Yes / No. Contract.lean. Replace `persistentHash32(secret)` with `persistentHash32(amount)`.

```text
Contract.lean:28:14: error: persistentHash32 requires a Bytes32 expression
```

## 10. Compare a hash with a number

Yes / Yes / No. Contract.lean. Replace `persistentHash32(secret), expected` with `persistentHash32(secret), amount`.

```text
Contract.lean:28:11: error: Bytes32 equality requires two Bytes32 expressions
```

## 11. Omit the spender assertion

Yes / Yes / No. Contract.lean. Delete `    assert eq(persistentHash32(secret), sender), "wrong spender"\n`. The contract compiled, then the test failed.

```text
Tests.lean:51:0: error: wrong spender: expected refusal: wrong spender, actual: accepted
  transfer(amount=15) at Contract.lean:35:3
```

## 12. Use a 256-bit amount

Yes / Yes / No. Contract.lean. Replace `public amount : UInt 32` with `public amount : UInt 256`.

```text
Contract.lean:7:18: error: unsigned width exceeds target maximum
```

## 13. Use the supply before reading the cell

Yes / Yes / No. Contract.lean. Delete `    read supply as before\n`.

```text
Contract.lean:28:15: error: unknown Noctium value 'before'
```

## 14. Use the private secret as a public map key

Yes / Yes / No. Contract.lean. Replace `insert balances[to]` with `insert balances[secret]`.

```text
Contract.lean:17:0: error: Contract.lean:32:5: undisclosed private parameter 'secret' at Contract.lean:5:3 reaches public map write key 'balances'; use disclose(...) for the released value
```

## 15. Misspell the owner cell

Yes / Yes / Yes. Contract.lean. Replace `read owner as` with `read owneer as`.

```text
Contract.lean:26:9: error: Unknown state 'owneer'.
help: Did you mean 'owner'?
```

## 16. Give the constructor a numeric owner hash type

Yes / Yes / Yes. Contract.lean. Replace `constructor(ownerHash : Bytes32)` with `constructor(ownerHash : UInt 32)`.

```text
Contract.lean:22:24: error: Noctium expression type mismatch. Expected Bytes32, found UInt 32.
help: Supply a Bytes32 value. For a map key, match the type before =>.
```

## 17. Leave the contract open

Yes / Yes / Yes. Contract.lean. Replace `  end\nend\n` with `  end\n`.

```text
Contract.lean:45:0: error: unexpected end of input; expected 'end'
```

## 18. Narrow a balance to eight bits

Yes / No / No. Contract.lean. Replace `cast(UInt 32, add(old, amount))` with `cast(UInt 8, add(old, amount))`. The contract compiled, then the test failed.

```text
Tests.lean:51:0: error: supply overflow: private call failed
  mint(amount=4294967295) at Contract.lean:32:5
```

## 19. Read the first recipient without guarding the lookup

Yes / No / No. Contract.lean. Replace `when known read balances[to]` with `read balances[to]`. The contract compiled, then the test failed.

```text
Tests.lean:51:0: error: mint and transfer: private call failed
  mint(amount=40) at Contract.lean:31:5
```

## 20. Sign Alice’s transfer as Bob

No / Yes / No. Tests.lean. Replace `send 2 2 3 15` with `send 3 2 3 15`.

```text
Tests.lean:51:0: error: mint and transfer: unexpected refusal: wrong spender (expected acceptance)
  transfer(amount=15) at Contract.lean:36:5
```

## 21. Leave the transfer rule unproved

Yes / No / No. Proof.lean. Replace `exact ⟨rfl, rfl, rfl, rfl⟩` with `skip`.

```text
Proof.lean:96:78: error: unsolved goals
⊢ transfer.name = "transfer" ∧
    transfer.effects = transferEffects ∧ transfer.effectGuards = transferGuards ∧ transfer.circuit.outputs = []
```

## 22. Use the amount as the account key

Yes / Yes / Yes. Contract.lean. Replace `balances[to] as known` with `balances[amount] as known`.

```text
Contract.lean:30:20: error: Noctium expression type mismatch. Expected Bytes32, found UInt 32.
help: Supply a Bytes32 value. For a map key, match the type before =>.
```

## 23. Store a wide sum without a checked cast

Yes / Yes / Yes. Contract.lean. Replace `cast(UInt 32, add(before, amount))` with `add(before, amount)`.

```text
Contract.lean:33:59: error: Noctium expression type mismatch; use an explicit narrowing cast. Expected UInt 32, found UIntRange 8589934591.
help: Widen the destination or check the range with cast(UInt 32, value).
```

## 24. Assert a number

Yes / Yes / Yes. Contract.lean. Replace `assert amount <= held` with `assert amount`.

```text
Contract.lean:39:11: error: Noctium expression type mismatch. Expected Bool, found UInt 32.
help: Use a Bool condition, for example eq(value, 0) for a number.
```

## 25. Misspell the input circuit

Yes / Yes / No. Contract.lean. Replace `uses mintInputs` with `uses mintInput`.

```text
Contract.lean:25:18: error: entrypoint requires a registered Noctium circuit
```
