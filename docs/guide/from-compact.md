# From Compact

This page writes one vault in both languages. An account is the hash of a secret. Anyone deposits, up to a limit per account that the constructor sets. Only a caller who knows the secret withdraws, and never more than the balance. Only numbers in the ledger change. No coin moves.

Read the [Compact vault](../../tests/CompactVault/Vault.compact) beside this one:

```lean vault
import Noctium
open scoped Noctium

noctium_circuit depositInputs where
  public account : Bytes32
  public amount : UInt 64
end

noctium_circuit withdrawInputs where
  private secret : Bytes32
  public amount : UInt 64
  output account : Bytes32 := disclose(persistentHash32(secret))
end

noctium_contract Vault where
  sealed cell limit : UInt 64
  cell latest : UInt 64
  map balances : Bytes32 => UInt 64
  constructor(maxBalance : UInt 64) where
    initialize limit := maxBalance
  end
  entry deposit uses depositInputs where
    read limit as max
    member balances[account] as known
    when known read balances[account] as old
    assert add(old, amount) <= max, "account limit exceeded"
    when add(old, amount) <= max insert balances[account] := cast(UInt 64, add(old, amount))
    write latest := amount
  end
  entry withdraw uses withdrawInputs where
    read balances[account] as held
    assert amount <= held, "insufficient balance"
    when amount <= held insert balances[account] := held - amount
  end
end
```

An exported Compact circuit becomes two blocks. The `noctium_circuit` declares the inputs and calculates from them. The `entry` names that circuit after `uses`, and reads and writes the ledger.

## Line by line

| Compact | Noctium |
| --- | --- |
| `import CompactStandardLibrary;` | `import Noctium`<br>`open scoped Noctium` |
| `export sealed ledger limit: Uint<64>;` | `sealed cell limit : UInt 64` |
| `export ledger latest: Uint<64>;` | `cell latest : UInt 64` |
| `export ledger balances: Map<Bytes<32>, Uint<64>>;` | `map balances : Bytes32 => UInt 64` |
| `constructor(maxBalance: Uint<64>) {` | `constructor(maxBalance : UInt 64) where` |
| `limit = disclose(maxBalance);` | `initialize limit := maxBalance` |
| `export circuit deposit(account: Bytes<32>, amount: Uint<64>): [] {` | `noctium_circuit depositInputs where`<br>`public account : Bytes32`<br>`public amount : UInt 64`<br>`entry deposit uses depositInputs where` |
| `const id = disclose(account);` | `public account : Bytes32` |
| `const added = disclose(amount);` | `public amount : UInt 64` |
| `const max = limit;` | `read limit as max` |
| `const old = balances.member(id) ? balances.lookup(id) : 0;` | `member balances[account] as known`<br>`when known read balances[account] as old` |
| `assert(old + added <= max, "account limit exceeded");` | `assert add(old, amount) <= max, "account limit exceeded"` |
| `balances.insert(id, (old + added) as Uint<64>);` | `when add(old, amount) <= max insert balances[account] := cast(UInt 64, add(old, amount))` |
| `latest = added;` | `write latest := amount` |
| `export circuit withdraw(amount: Uint<64>): [] {` | `noctium_circuit withdrawInputs where`<br>`public amount : UInt 64`<br>`entry withdraw uses withdrawInputs where` |
| `const taken = disclose(amount);` | `public amount : UInt 64` |
| `witness ownerSecret(): Bytes<32>;` | `private secret : Bytes32` |
| `const id = disclose(persistentHash<Bytes<32>>(ownerSecret()));` | `output account : Bytes32 := disclose(persistentHash32(secret))` |
| `const held = balances.lookup(id);` | `read balances[account] as held` |
| `assert(taken <= held, "insufficient balance");` | `assert amount <= held, "insufficient balance"` |
| `balances.insert(id, held - taken);` | `when amount <= held insert balances[account] := held - amount` |

- **Constructor.** Its parameters are public, so they need no `disclose`. Later calls can write a `cell`, but not a `sealed cell`.
- **Private input.** For a witness that only returns a secret, declare a `private` input and use its name. The test or the application supplies the value with the call. For a value that the application calculates during the call, see [witnesses](../language/witnesses.md).
- **Skipped read.** When `known` is false, the read is skipped and `old` is zero. A read without `when` refuses a missing key.
- **Sum.** `add` gives a wider number, so the sum does not wrap. The `cast` back to `UInt 64` refuses a number that is too large.
- **Account from a hash.** Both hashes give the same 32 bytes. The key of a map is public, so the hash needs `disclose`. To name the account in the call instead, [compare it with the hash](owner.md#who-gets-to-spend).
- **Hash of a declared value.** `persistentHash<T>(v)` becomes `persistentHash(v)`, and `persistentCommit<T>(v, r)` becomes `persistentCommit(v, r)`. The type comes from the declaration of `v`.
- **`when` after `assert`.** The assertion refuses the call. The guard skips the calculation for a refused call. Without the guard, the test of a refused withdrawal stops with `unsigned subtraction underflow`.

## Compact forms that we refuse

Each form on the left stops the check with this message. Write the form on the right.

| Compact habit | Message | Noctium |
| --- | --- | --- |
| `pragma language_version 0.30;` | `unexpected identifier; expected command` | No such line |
| `sealed cell limit : Uint<64>` | `unexpected token '<'` | `sealed cell limit : UInt 64` |
| `initialize limit = maxBalance` | `Use ':=' for assignment instead of '='.` | `initialize limit := maxBalance` |
| `let old := known ? balances.lookup(account) : 0` | `Use select for two evaluated values instead of '?'.` | `when known read balances[account] as old` |
| `assert old + amount <= max, "account limit exceeded"` | `Use add instead of '+'.` | `assert add(old, amount) <= max, "account limit exceeded"` |
| `write latest := amount as UInt 64` | `unexpected token 'as'` | `write latest := amount` |
| `assert(amount <= held, "insufficient balance");` | `unexpected token 'assert('` | `assert amount <= held, "insufficient balance"` |

## Test it

The [tests](../../tests/CompactVault/Tests.lean) make one good withdrawal and refuse one above the balance. `call` expects success. `refuse` expects the message. [The same calls in Compact](../../tests/compact/guide-vault.mjs) give the same balances and refusals. Neither run makes a proof. Do not copy the secrets of the tests: everyone can read them. Use 32 random bytes for each secret. From a [source checkout](README.md#run-from-a-source-checkout), run `.lake/build/bin/noctium test tests/CompactVault`.

Next, read [an owner and a transfer](owner.md) for accounts, [testing](testing.md) for more tests, or [prove one rule](proof.md). The [cheat sheet](cheat-sheet.md) lists the other forms.
