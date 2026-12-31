# Deploy the faucet on a disposable node

Generated `sequences` and the localnet test runner lack native hash evaluation, so use a `unit` with `noctium test` for `poseidon2` or `transientHash`.

Use the installed tools from inside `Faucet`. Keep the last test named `six claims`. Use synthetic inputs only. The public development seed pays fees. The node runs older development rules, ledger 10.1.0.0-rc.0, so this test says nothing about an rc.2 node.

Start Docker Desktop with at least 3 GiB for the node and leave 2 GiB free on the temporary volume. Use a local Docker socket. The tool checks both pinned images before starting a container. If one is missing, run the exact `docker pull` command printed and retry. Prepare the [six proving files](README.md) before deployment or allow the first run to fetch missing files. Offline mode covers parameter downloads only. Docker and the local node still need their own connections. Leave `LEDGER_PORT` unset for a free loopback port.

```sh
noctium localnet . --save-evidence
```

Disposable tests always lock the verifier. Each run creates a fresh chain. Omit `--save-evidence` on repeat runs.

Localnet runs the last test in `Tests.lean` by default. To choose another one, add `--test "six claims"` with its full name, without `--save-evidence`. The node supplies block time and ignores `warp`. Start the chosen sequence at `deploy`. Earlier tests often start from different deployments. Run `noctium test` for the whole suite. Use one contract. Supply constructor arguments and initial private values at `deploy`. Each call selects its own operation. The client checks scalar cells, maps with scalar keys and values, scalar sets and counters against the finalized ledger. A nested map named `history`, for example, stops the run before deployment with the contract, operation and field name. Leave the registry pair out of this run.

Private reads use the caller’s test wallet. The client stages writes and commits them to this wallet after full acceptance. A refusal leaves the ledger and every wallet unchanged. The saved transcript omits private values. Keep secrets out of assertion messages, which appear in the transcript.

Compare the ledger lines with [the six claims](testing.md). Deployment starts at 100 with no balances. Claim 1 leaves 88 and stores 12 for account 7. The client discards the submission reply, reopens the journal and waits for the same transaction. Claims 2, 3 and 4 fail locally before submission. Claim 5 spends the last 88 on account 8. Claim 6 fails locally. Account 9 stays absent. Only claims 1 and 5 get proofs and reach the ledger.

One run printed `call 1 claim provingMs=50 rows=124 k=9 fee=190442762077534 peakRssBytes=124813312`. The time covers the operation proof in milliseconds. Rows count the circuit’s work, excluding custom gates and lookups. The proof system sets aside 2^k rows, including overhead. Here k=9 gives 512 rows. The fee counts DUST paid by the signed transaction in base units. Memory reports the highest resident byte count sampled for the native client during this proof. Sampling every five milliseconds might miss shorter peaks. Your timings, memory and fees will vary.

A local refusal prints the message that the test expects, for example `call 2 refused locally before submission, expected refusal: "already claimed"`. The client only observes that it could not prepare the call. `noctium test` checks the message itself before the node starts. There is no proof or fee for a refused call.

Keep the address, heights, transaction IDs and public values from `localnet.txt` with `keys/Token.claim.verifier`. For several operations, look for one verifier per operation in `keys/`. Saving requires a fresh directory and transcript. The command removes its node, journal and proving key. The text alone proves no finality to a reviewer.

To try another sequence, copy [the token contract](../../tests/LocalnetToken/Contract.lean) and [its tests](../../tests/LocalnetToken/Tests.lean) into a fresh project. Run the same command. Mint gives account 7 a balance of 100. Transfer moves 35 to account 8. The next transfer asks for 66 and prints `call 3 refused locally before submission, expected refusal: "insufficient balance"`. Call 4 uses an account without a balance and prints `"sender has no balance"`. Compare ledger steps 2, 3 and 4. All show balances of 65 and 35 and a supply of 100. The tests also check the private nonce stayed at 2.

For a set and counter, use the first [Vault example](../../tests/guide-cases/language.md) as `Contract.lean` and copy [its sequence](../../tests/guide-cases/VaultTests.lean.in) to `Tests.lean`. The constructor sets the limit to 20. Deposits of 12 and 4 leave one member in `seen`, two deposits and a total of 16. A deposit of 21 prints `"deposit exceeds the limit"`.

## Switch wallets in one test

Use the same [wallet snapshots](testing.md) with `noctium test` and `noctium localnet . --test "two wallets"`. Each wallet holds separate private state for one contract, and the funded development wallet pays every fee.

Each `deploy` in the test sets up a snapshot. Only the first call supplies the constructor for the network deployment. Keep the latest ledger when switching callers. If you reuse an earlier wallet after a successful write, localnet stops before submission with `discontinuous state before call` and the call number.

## Answer a witness from the wallet

Add `--witnesses ./wallet.mjs` to the disposable command above. The path starts at your working directory. Use a trusted module and synthetic values. The module runs with your account’s access.

Export a function named after the witness. In [Gate](../../tests/LocalnetWitness/Contract.lean), [findSecret](../../tests/LocalnetWitness/wallet.mjs) receives an object with a `minimum` field and returns a promise for an unsigned 32-bit integer. The test supplies a synthetic answer through `TEST_WALLET_VALUE`. Choose a value greater than 42.

Use `bigint` for integers and native fields, `boolean` for flags and `Uint8Array` for fixed bytes. A second argument supplies `operation` and `capability`. Each request starts a fresh process with a five-second limit. A missing function, exception, timeout, wrong type or value outside the declared range stops the run before proving. Localnet discards the module’s standard output and error streams.

[Tests.lean](../../tests/LocalnetWitness/Tests.lean) supplies a sample answer for Lean. The callback replaces the sample in the private circuit input before native replay. Keep the same request arguments, expected ledger, wallet updates and outcomes. Replay checks those expectations before deployment. The callback receives no live ledger, address or wallet snapshot. Those require running the callback after deployment against each finalized state. Keep private answers out of public contract fields and messages.

## Keep one deployment

The run above removes its chain. To keep a chain and a deployment between commands, run these from the project directory:

```sh
noctium node start
printf '%s\n' '{"cap_":"100","Wallet_nonce":"0"}' | noctium deploy --authority locked 3<&0 </dev/tty
printf '%s\n' '{"recipient":"7","amount":"100","sequence":"1"}' | noctium preview mint 3<&0
printf '%s\n' '{"recipient":"7","amount":"100","sequence":"1"}' | noctium call mint 3<&0 </dev/tty
noctium read
noctium node stop
```

Use `noctium preview OPERATION` with the same descriptor 3 inputs as `call`. Preview reads the finalized ledger and your saved wallet, then prints the height and public changes or a refusal. Values made public by `disclose(...)` appear in preview output and logs even if you never send the call. Preview skips proof generation, signing, wallet updates and submission. State can change before a later call. A later call is prepared anew and waits for your `yes`. We have tested preview without a node only. No run against a live node is recorded.

The inputs belong to [the token contract](../../tests/LocalnetToken/Contract.lean). The pipe carries them on descriptor 3 and leaves the terminal free for your approval. Each deployment and call shows its DUST cost and waits for `yes`. After an edit of `Contract.lean`, such as a new comment, `noctium call` compiles it once and goes on only if the deployed contract is the same. The node keeps its chain in a Docker volume, so the deployment is still there after the next `noctium node start`. If a command stops before it finishes, run `noctium read`. It settles the original transaction by observation. One node serves all projects on the machine. The [design](../designs/persistent-local.md) states what the session directory holds.

[Next, hand over the contract](audit.md)

The example chooses a permanent lock. Nobody changes those rules after deployment. For a local contract with a public development owner, deploy with `--authority 1 dev-owner` instead. After editing the entry bodies, run the `upgrade` command with the same `--authority 1 dev-owner`. Review the [replacement rules and recovery steps](../designs/change-live-contract.md) before approving.
