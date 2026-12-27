# Shielded coins

A contract receives, stores, sends, merges and mints shielded coins with the forms on this page. [`tests/Coins.lean`](../../tests/Coins.lean) uses each of them.

## Receive and store a coin

```lean
noctium_circuit depositInputs where
  private offered : OfferedCoin
  private key : Bytes32
end

noctium_contract Deposits where
  cell balance : UInt 128
  tree coins : Bytes32 => Coin

  entry deposit uses depositInputs arguments [offered, key] where
    receiveCoin(disclose(offered), nativeToken()) as coin
    insert coins[disclose(key)] := coin
    read balance as before
    write balance := cast(UInt 128, add(before, coin_value))
  end
end
```

An `OfferedCoin` is a coin that the caller describes: a nonce, a color and a value. Only `receiveCoin` can use one, so a contract cannot credit the value of an `OfferedCoin` that it did not receive. The result is a `Coin`. Read its fields as `coin_nonce`, `coin_color` and `coin_value`.

`receiveCoin` also takes the three values from another source: `receiveCoin(fields(nonce, color, value), acceptedColor) as coin`.

## Name the color

The second argument is the only color that the call accepts. Anybody can mint a token of their own, and a coin of that token has a value like any other. A contract that adds up values without a check of the color credits worthless tokens.

| Second argument | Accepts |
| --- | --- |
| `nativeToken()` | the color of the native token |
| `tokenType(domain, address)` | the token that this contract address mints for this domain |
| a value from the state | the color that the contract stored earlier |
| `anyColor` | every color |

Use `anyColor` when the contract keeps one balance per color, and use `coin_color` in the key of that balance.

The compiler refuses a color that the caller chooses: an input, a value computed from an input, the result of a typed call to a contract that the caller names, the color of the offered coin itself, or a token of the calling contract. This covers `tokenType(domain, address)` when the domain or the address comes from the caller. Write `anyColor` if you mean that.

The compiler does not check how a color came into the state. It accepts these three colors, although the caller can have chosen them:

- a color from the state, if anybody can write it
- a color that the call reads under a key that the caller chooses, if one of the entries is not acceptable
- the color of a coin in the state, if that coin came in with `anyColor`

## Two ways to lose a coin

**A coin in the state is only a note until it is received.** The ledger does not compare the state of a contract with the coins that the contract owns. `receiveCoin` makes the claim that the ledger checks. A coin that you write down with `knownCoin` and never receive cannot be spent.

**A write replaces what was there.** The state holds the only record of the nonce that the contract needs to spend the coin. When the record goes, the coin is lost.

| Operation | Effect on the coin that was there |
| --- | --- |
| `insert coins[key] := coin` | refused if the key is in use |
| `write pot := coin` on a Cell | lost |
| `remove coins[key]` | lost, unless the call read it first and uses it |
| `popFront queue` | lost, unless the call read the head first and uses it |
| `reset` | all coins in it are lost |
| `remove vaults[owner]` on a Map of Maps | all coins under that owner are lost |

`write` does not work on a Map of coins. To replace a coin in a Map, read it, send or merge it, remove the key and insert the new coin.

Two writes to one Cell in one call lose the first coin, and the compiler counts both coins as used:

```lean
write pot := first
write pot := second
```

**A spent coin can still be stored.** After `sendCoin(coin, ...)` or `mergeCoins(coin, ...)` the name `coin` still exists. If you store it, the state holds a coin that nobody can spend. Store the change or the merged coin instead.

Give deposits and the results of your own operations separate keys. If a caller can choose the key of a deposit, the caller can take the key that a later merge needs, and that merge then fails.

## Use every coin

The result of `receiveCoin`, `mergeCoins` and `mintCoin`, and the change of `sendCoin`, must be used on every path of the entry: store it, send it, merge it, return it, or give it up with `discard coin`. Otherwise the contract does not compile. `discard` keeps no record of the coin, so the coin is lost. A coin that one arm of an `if` discards cannot be used after the `if`.

`if` checks each arm:

```lean
receiveCoin(disclose(offered), nativeToken()) as coin
if disclose(flag) then {
  insert coins[disclose(key)] := coin
} else {
  discard coin
}
```

A coin that you read from the state has no such check. After `read coins[key] as coin` and `remove coins[key]`, use the coin.

## Coins and the checkpoint

The ledger can divide a call at a `checkpoint`. It does so when the whole call takes too long for the guaranteed part of a transaction. If the part after the checkpoint then fails, the ledger keeps the part before it, with its coins. Each part therefore settles its own coins:

- A coin that the call receives, mints, merges or gets as change must be used before the checkpoint. Otherwise the contract does not compile: a failure after the checkpoint would leave the contract with a coin and no record of it.
- Such a coin cannot be sent or merged after the checkpoint. The ledger spends a new coin only in the part that created it, or in a later block.
- A `checkpoint` in one arm of an `if` counts for everything after the `if`.

```lean
receiveCoin(disclose(first), nativeToken()) as kept
write pot := kept
checkpoint
receiveCoin(disclose(offered), nativeToken()) as coin
insert coins[disclose(key)] := coin
```

To use a coin on both sides, store it before the checkpoint and read it back after it. If the second part fails, the contract keeps the coin and the first record:

```lean
receiveCoin(disclose(offered), nativeToken()) as coin
write pot := coin
checkpoint
read pot as stored
insert coins[disclose(key)] := stored
```

Two mistakes compile. Neither is checked:

- A coin from the state that you remove before the checkpoint and send after it. If the second part fails, the contract still has the coin and its record is gone. Remove and send in the same part.
- A coin that you store before the checkpoint, read back after it and send. If the ledger divides the call there, the runtime cannot build the transaction, and the call fails.

A call without a `checkpoint` has one part. So does a call that fits into the guaranteed part as a whole: then both sides of the checkpoint succeed or fail together. The runtime puts the coins of each call, and the coins of the wallet that pay for them, into the part that needs them.

A prepared call can be refused if the contract's state changes before it is sent. Prepare it again from the new state.

Use `bind_shielded_call` for either outcome of a conditional payment. When both transaction parts have no offer, the host binds the proved call through ordinary funding. The same proof and contract state binding apply.

## Send a coin

```lean
read coins[disclose(key)] as coin
remove coins[disclose(key)]
sendCoin(coin, contractOrUser(disclose(isContract), disclose(recipient)), disclose(amount))
  as (sent, change)
when change_isSome insert coins[disclose(changeKey)] := change
```

- The recipient is a `ContractAddress` or a `ZswapCoinPublicKey`. For raw bytes, `contractOrUser(isContract, bytes)` says which one it is. A `UserAddress` cannot hold a shielded coin.
- `sent` is a plain record for the recipient. Return it or give it to the call that receives it. It cannot be stored as a `Coin`.
- If the recipient is known only in the call, it can be the contract itself. Such a call is refused, because the contract would own a coin without a record of it. To allow it, store the coin with `when sent_isOwn insert coins[key] := sent`, or write `discard sent`. A coin that the contract discards is lost.
- `change` exists when the amount is smaller than the value of the coin. `change_isSome` says so. Store it under `when change_isSome` or inside `if change_isSome`.
- An amount larger than the value of the coin fails.

A call can receive a coin, store it, read it back, send it and store the change, for a Cell, a Map and a List. It can also send a coin that a call stored in an earlier block. The runtime finds out which. A later transaction of the same block cannot send the coin.

## Divide a coin

Name the contract's own address as the recipient. Then both results are coins of the contract, and both must be used:

```lean
readSelf as own
sendCoin(coin, own, disclose(amount)) as (part, change)
insert coins[disclose(partKey)] := part
when change_isSome insert coins[disclose(changeKey)] := change
```

## Merge coins

`mergeCoins(a, b) as merged` spends two coins of one color and gives one coin with the sum. It fails for two colors, for a sum above 2^128 - 1, and for one coin named twice.

An unwritten or reset Cell reads as a coin of zeros, and no such coin exists. A call that reads the Cell, merges and writes the result therefore fails the first time. Give the first coin its own entry, or keep the coins in a Map and ask `member` first:

```lean
member coins[bytes32("pot")] as found
if found then {
  read coins[bytes32("pot")] as before
  remove coins[bytes32("pot")]
  mergeCoins(before, coin) as merged
  insert coins[bytes32("pot")] := merged
} else {
  insert coins[bytes32("pot")] := coin
}
```

## Mint coins

| Form | Result |
| --- | --- |
| `mintCoin(domain, amount, nonce) as coin` | a `Coin` of this contract |
| `mintCoinTo(domain, amount, nonce, recipient) as paid` | a coin for another recipient, as a plain record; `paid_isOwn` works like `sent_isOwn` |

The amount is a `UInt 64`. Never use one nonce twice for the same domain and amount.

## Record a coin that the contract already owns

`knownCoin(fields(nonce, color, value)) as coin` makes a `Coin` without a claim. Use it when the coin came in with another call and only its description comes in now. Nothing checks that the contract owns the coin.

In an audit, search for `knownCoin`. It is the only form that makes a `Coin` from plain values without a claim.

## Where a Coin can be stored

A Cell, a List, a Set and the values of a Map can have the type `Coin`. A `Coin` cannot be part of another record. Constructors cannot write a coin.

These types work as the key of a Map of coins:

- `Native`, `Bool`, `UInt` and `Bytes`
- `OpaqueString`, `OpaqueBytes`, `JubjubPoint` and `JubjubScalar`
- the field elements and points of Secp256k1, Secp256r1 and Curve25519
- a record whose fields are `Native`, `Bool`, `UInt`, `Bytes` or `JubjubPoint`

Maps with scalar values and Sets accept `OpaqueString`, `OpaqueBytes`, `JubjubPoint` and `JubjubScalar` keys. The same keys work in nested paths and flat key records. See [the collection cases](../../tests/OpaqueMapKeys.lean).

A plan with binary keys declares `compact-key-v1`. Every binary input in the plan uses the raw Compact atom. Empty keys are valid. Nonempty text and binary keys must end in a nonzero byte. Set `compactBinaryKeys` in the Lean evaluation context for these plans. Ordinary binary value storage keeps `suffix-01-v1`. The runtime refuses a plan combining binary keys with suffix-coded binary storage.

## Who refuses a repeated coin

A call that makes the same kind of claim twice for one shielded coin is refused. You do not need a check for that.

Between calls, the ledger compares the coins. It refuses a coin that is already spent, and a new coin that is identical to one that exists. So a caller cannot offer a coin that the contract already stores.

A call can receive a coin and send the same coin on. That is one receive and one spend, and it is allowed.

`require` checks, such as the accepted color, the free key and a payment to the contract itself, are different: the circuit itself refuses the call.
