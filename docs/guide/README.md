# Build a token for Midnight

For a line-by-line comparison, start with [From Compact](from-compact.md) or [From Solidity](from-solidity.md). The installed tools cover local checks, optional deployment on a disposable Docker node and a report for review.

Midnight records public state on a shared ledger. A caller supplies inputs and proves that they satisfy the circuit. The ledger checks this proof. It cannot tell whether the contract says what its author meant. A private input is not in the public list of inputs. Public results can still reveal something about it.

Noctium lets you write those rules in a Lean file. You’ll build a faucet with 100 test tokens. Each account number gets one claim. These balances belong to your contract. Anyone chooses the account and the amount. Never put funds behind this example.

## The target profile

The compiler targets ledger version 10.1.0.0-rc.2. The proof circuit format (ZKIR) is 4.0.0-rc.2. Use it with test data on Midnight’s local development network only. The local node runs an older ledger version, 10.1.0.0-rc.0. You need no wallet or node to finish the code.

## Install on an Apple silicon Mac

The commands in this section use the installed tools. The tools are built for macOS 13.5 or later. We have not tested this minimum.

No release has been published, so there is no signed archive to download. The source is public. The [local build](../../scripts/release/local-install.md) makes the folder `noctium-macos-arm64` that this guide uses. That page lists the tools you need. By default the build stops below 60 GiB of free disk space. To compile a contract without this folder, follow [Build it](../../README.md#build-it). To test one from a source checkout, follow the [example guide](../../examples/README.md#build-and-test-a-project).

If a release is published later, follow the [signature and digest checks](../../scripts/release/release-guide.md#check-a-release-that-you-downloaded) before running the installer. Get the public key independently. From the download folder, run `bash install.sh install . /path/to/noctium-release.pub "$HOME/noctium-macos-arm64"`. The installer requires a new destination. Keep the whole folder together, including the replay program and signed parameter list in `profiles/pins.json`.

Once the tools are installed, compilation and replay need no downloads. The first proof or local deployment prints each missing file, HTTPS URL and byte count before fetching up to six files (3,630,897 bytes) from `srs.midnight.network`. Midnight’s server sees your IP address and requested path. Noctium sends no project files, proof inputs or telemetry with these requests. To prepare early, run `noctium parameters fetch`. Noctium checks each length and SHA-256 before moving the temporary file into `$HOME/Library/Caches/noctium/parameters` and checks again before use. Redirects and changed files stop the command.

For an offline Mac, transfer the cache directory from a prepared machine, keeping the `dust/11` subdirectory. Run `noctium parameters import /path/to/parameters` and `noctium parameters check`. Import checks the same pins and replaces damaged files. Set `export NOCTIUM_OFFLINE=1` to forbid parameter downloads. A missing file stops the run by name. A complete cache needs no network for proofs.

Lean runs project code during builds. Start in an empty working directory.

```sh
export PATH="$HOME/noctium-macos-arm64/bin:$PATH"
noctium new Faucet
noctium test Faucet
cd Faucet
```

Repeat the `export` line in each new terminal, including your editor’s terminal. After `new`, run `noctium test Faucet`. Leave `Brief.json` until [review](audit.md). On page 8 you’ll lock the code used to check proofs. The `localnet` command, which starts a disposable node, accepts no other choice.

The starter tracks a shared price, initially 5. `PASS build` means Lean built the project contract. The compiler emits files in a temporary directory. “Not a deployable contract bundle” means these files describe computations and state for local checks. Deployment needs more, including keys.

Read the three `PASS` lines in order. The unit test refuses an update based on a stale price. The property test tries 17 new prices. The “state machine” test carries the price through a change, a stale update and a retry. Expect `3 passed, 0 failed`, then `PASS compiled circuit replay (21 calls)`. Replay runs the recorded calls against compiled circuits. Both stages must pass. Neither generates a proof or sends a transaction to a node. Replay uses Midnight’s ledger code on your machine.

The “Changed values” block is part of a normal run. Some changes produce another valid call. Read the [counts and reasons](testing.md#values-that-a-dishonest-prover-changes) before treating a difference as a failure.

The last three lines of the starter check the source API (`noctium_require_source_api`), the Midnight target (`noctium_require_target`) and the Lean version (`#guard`). Replacing the whole file drops those checks. For your own project, keep the three lines at the bottom of `Contract.lean`, after the last `end`.

Open `Faucet` in your editor. The owner example uses a second project and then returns to `Faucet`. Leave the files created by Lake, Lean’s build tool, and `lean-toolchain` in the project. Each page replaces the whole named file unless instructed to append. Stop on unexpected errors. Page 5 includes one deliberate failure.

1. [Spend from a reserve](first.md)
2. [Give each account a balance](state.md)
3. [Choose what becomes public](privacy.md)
4. [Refuse invalid claims and compile](checks.md)
5. [Test a sequence](testing.md), then try [An owner and a transfer](owner.md) and [a two-voter ballot](ballot.md). For two contracts, see [a vault and a token in one transaction](pairs.md)
6. [Prove one rule](proof.md)
7. [Require a second contract](calls.md)
8. [Deploy on a disposable node](localnet.md)
9. [Hand over for review](audit.md)

Keep the [cheat sheet](cheat-sheet.md) nearby. Before choosing a contract design, check [what you cannot do yet](limits.md).

## Run from a source checkout

After [building the tools](../../examples/README.md#build-and-test-a-project), stay in the checkout root, beside `profiles/`. Try the [ballot](ballot.md). Replace `examples/Ballot` with your project path for your own work.

1. Check the source with `.lake/build/bin/noctium check examples/Ballot/Contract.lean`.
2. See what a successful call reveals with `.lake/build/bin/noctium check examples/Ballot/Contract.lean --public`.
3. Run the tests with `.lake/build/bin/noctium test examples/Ballot`.

If you see “cannot read target manifest” inside the project folder, return to the checkout root. The source build looks for the default profile relative to your working directory.

## Reuse an owner rule

A [call to a second contract](calls.md) does not pin another project or add an entry to an imported contract. For a second operation on the same balances, put both entries in one contract, as in [mint and transfer](owner.md). Test each entry against the rule you need. The owner check on mint does not protect transfer.

## Generate a TypeScript client

Follow the [Node example for mint](../../sdk/typescript/README.md#try-the-generated-typescript-client) to generate the client and handle a refused input without Docker. To read a balance you need a serialized ledger snapshot. For live calls, start with the [Docker requirements](localnet.md).
