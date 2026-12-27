# Local Ledger 10 stack

A disposable development chain from Midnight's published images, pinned by digest in `stack.mjs`:
node 3.0.0-beta.1, indexer 4.5.0-rc.0 and proof server 10.0.0-rc.2. Node and indexer are built from
ledger 10.1.0.0-rc.0, and our runtime uses 10.1.0.0-rc.2, so a run here does not test the rules of rc.2 on
a node. The stack uses public development keys and holds no value. It is separate from the `noctium-dev`
stack in names, network and ports.

```sh
npm ci --prefix scripts/preview --ignore-scripts      # the wallet
npm ci --prefix scripts/localnet10 --ignore-scripts   # the ledger package that counter.mjs reads state with
node scripts/localnet10/stack.mjs params                                      # once: public parameters
node scripts/localnet10/stack.mjs run node scripts/localnet10/wallet.mjs      # a transfer
```

`run COMMAND` starts the stack, checks the runtime version, the genesis block, finality, the indexer
and the proof server, runs the command and removes the stack, also after a failure.

One stack runs at a time on a machine, for all checkouts: names and ports are fixed. A second `run` or
`params` waits until the first ends. It holds `127.0.0.1:29945` as the lock. A run that was killed can
leave its containers; the next run then stops and prints how to remove them.

| Service | Address |
|---|---|
| Node RPC and WebSocket | `127.0.0.1:29944` |
| Proof server | `127.0.0.1:26300` |
| Indexer | `http://127.0.0.1:28088/api/v4/graphql` |

`params` is the only step with a network connection. The proof server fetches Midnight's public
parameters and checks their digests. They go to `build/experiments/l10/params`, or to
`NOCTIUM_L10_PROOF_CACHE`. The proof server fetches the sizes k = 10 to 15 by itself. `params` also asks
for k = 9, which the counter needs, and k = 16, which the largest coin circuits need.

`wallet.mjs` sends an unshielded and a shielded transfer from the genesis wallet of the development
chain. It reads the result from the indexer and the node. The wallet is the one of the
[Preview scripts](../preview/README.md), on this network. The seed of the genesis wallet is public.
Never use it on a public network.

## Fund a local wallet

With the disposable stack running, pass the receiver's unshielded address as one argument.

```sh
node scripts/localnet10/wallet.mjs fund undeployed "$ADDRESS"
node --test scripts/preview/funding.test.mjs
```

The command checks the network ID, the full Bech32m address and the node's development genesis hash.
The genesis wallet sends 1,000,000,000,000 base units of unshielded NIGHT. The receipt shows the
finalized transfer. The receiver must register the new NIGHT outputs for DUST generation and wait for
enough DUST to pay fees. The transfer sends no DUST. Stopping the disposable stack discards the funds.

Midnight's toolkit 3.0.0-beta.1 can talk to the running stack from its network:

```sh
docker run --rm --network noctium-l10 --entrypoint /midnight-node-toolkit \
  midnightntwrk/midnight-node-toolkit@sha256:dda61f30d1a596f658398a47fcf2746184acfc765befde1ddda7543c52a22cdc \
  show-ledger-parameters --read-from-rpc-url ws://noctium-l10-node:9944
```

## Counter through our own runtime

```sh
node scripts/localnet10/runtime.mjs
```

This compiles `examples/midnight/Counter.lean`, lets `noctium-bundle` make the keys from the checked
circuit, and deploys and calls the contract through `runtime/` on a new stack. It refuses to start with uncommitted changes. The
node must refuse a changed proof (error 115), a changed commitment (123) and another network (166). The
call survives a lost acknowledgement and a restart, and the finalized state equals the predicted state.
The last output is the record of the run, with the commit, the compiler digest and the SHA-256 of source and circuit.

`prepare DIRECTORY` does only the builds. `submit DIRECTORY RUNTIME_TEST_BINARY` does only the part on a running stack.

## Coins through our own runtime

```sh
node scripts/localnet10/coins.mjs
```

This compiles `tests/CoinClaims.lean`, makes one bundle for each entry, and runs the test
`a_node_settles_the_coins_of_each_part_once` on a new stack. Its calls receive, store, read back,
send, merge and mint coins, before and after a `checkpoint`, and pay a stored and a received coin under a
condition. After each call the test reads the contract state, the coin commitments and the nullifiers from
the node. It also sends calls that the node must refuse. It refuses to start with uncommitted changes.

The circuits need the public parameters up to k = 16. If the run reports that k = 16 is not in the cache,
your folder is from an older `params`: run `node scripts/localnet10/stack.mjs params` again.

A fresh run writes `docs/development/coin-claims-localnet-receipt-v2.json`. A matching sealed run keeps its original receipt and compiler. The earlier file stays as history. The record names the commit, the
target, the compiler, the contracts, each finalized call with its block, the circuit digests, and each
refused call with the answer and the logged reason of the node. It also names the ledger release of the node,
10.1.0.0-rc.0, and of our runtime, 10.1.0.0-rc.2. The script finds the reason by the transaction. It
writes no record if a reason is missing or is not the expected one, or if the number of finalized or
refused calls is not the number in the script. `submit DIRECTORY RUNTIME_TEST_BINARY` does only the part on a running stack.

## Raw claims through our own runtime

```sh
node scripts/localnet10/raw-claims.mjs
```

A raw claim is `claimShielded(kind, digest)`: the contract names a coin only by its commitment or its
nullifier, and the transaction must move that coin. This compiles `tests/RawShieldedClaims.lean`, and
`tests/RawClaimCoins.lean`, which mints the first coin of the test wallet. It then runs the test
`a_node_settles_raw_claims_only_with_their_coins` on a new stack:

- a wallet pays coins that the contract receives
- one transaction spends a part of a coin, with claims for its nullifier, the payment and the change
- one transaction merges two coins, with claims for both nullifiers
- a wallet pays a coin to somebody else, because the call demands it

After each it sends transactions that the node must refuse: a claim is missing or names another coin, the
wallet pays another person, two calls make one claim, or a coin is spent already. A call that makes the same
kind of claim twice for one shielded coin is refused. Our host refuses it before it makes a transaction.
The host's text does not name the reason. Before each of these refusals the host therefore accepts two calls
with the same digest and the same state: one makes the claim once, the other makes one claim of each kind.

The test builds the transactions with several calls itself. At the end it writes
`docs/development/raw-claims-localnet-receipt.json` under the same conditions as the coin record. The record
also names the compiler digest, every claim, and who refused each call.

## Counter from the ledger crates

```sh
node scripts/localnet10/counter.mjs
```

The test creates a fresh wallet in memory, funds its address through the command above, registers
NIGHT for DUST and pays for deployment and calls from this wallet. After each invalid proof rejection,
the test releases the wallet's DUST reservation for the refused transaction.

This compiles `examples/midnight/Counter.lean` with our compiler, builds `counter/` and runs two counters on
a new stack: ours, and `counter/counter.compact` as compactc 0.38.0 compiled it
(`counter/counter.compactc.zkir`, compiler commit `d542da7d7b9ea109ecf73f44eca43e7bdeedcc56`, with
`--feature-ledger-10`). For each it deploys the contract, checks that the node refuses a call with one
changed proof byte and a call with a valid proof of another transaction, both as `InvalidProof` with
the counter still 0, and then makes the call and reads 1 from the node.

Keys, proofs and transactions come from these commits. `counter/Cargo.lock` holds the full set.

| Source | Release | Commit |
|---|---|---|
| midnight-ledger | `ledger-10.1.0.0-rc.2` | `e95ea686c5c586be7607af360b24f8e296cf6114` |
| midnight-zkir | `zkir-4.0.0-rc.2` | `57039d9cb4648424f563197b07be89dd198df704` |
| midnight-zk | `midnight-zk-stdlib-v3.0.0-rc.2` | `4575056ad96a2e70321f0bd8577dea2cd8d8b2e3` |

The circuit of our compiler is used byte for byte. The run stops if its version is not 4.0, if the
compiler's metadata holds no SHA-256 for it, or if the file has another one.

This shows that the node accepts our circuit and its proof. It does not show that our complete
contract output works: the ledger program of the call and the first state are written by hand in
`counter/src/main.rs`. They do not come from the compiler's plan, and the Noctium runtime and SDKs
are not used.

The gas of a call has to follow from the ledger parameters of the chain. They differ from the
`INITIAL_PARAMETERS` of the crate.
