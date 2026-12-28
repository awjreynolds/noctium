# Build a token for Midnight

Start with [From Solidity](from-solidity.md) for a line-by-line comparison. The installed tools cover local checks, optional deployment on a disposable Docker node and a report for review.

Midnight records public state on a shared ledger. A caller supplies inputs and proves the contract rules hold. The ledger checks the proof. A private input stays with the party making the proof.

Noctium lets you write those rules in a Lean file. You’ll build a faucet with 100 test tokens. Each account number gets one claim. These balances belong to your contract. Anyone chooses the account and the amount. Never put funds behind this example.

## The target profile

This release targets Midnight’s local development network only. The ledger version is 10.1.0.0-rc.2. The proof circuit format (ZKIR) is 4.0.0-rc.2. You need no wallet or node to finish the code.

## Install on an Apple silicon Mac

The archive is built for macOS 13.5 or later. We have no older Mac to verify the minimum.

There is no public download yet. The signed archive, installer, signature and signing key are unpublished. For now, read the [first contract](first.md) or browse the [Noctium source](https://github.com/awjreynolds/noctium).

After publication, follow the [signature and digest checks](../../scripts/release/release-guide.md#check-a-release-that-you-downloaded) before running the installer. Get the public key independently. From the download folder, run `bash install.sh install . /path/to/noctium-release.pub "$HOME/noctium-macos-arm64"`. The installer requires a new destination. Keep the whole folder together, including the replay program and signed parameter list in `profiles/pins.json`.

Compilation and replay need no downloads. The first proof or local deployment prints each missing file, HTTPS URL and byte count before fetching up to six files (3,630,897 bytes) from `srs.midnight.network`. Midnight’s server sees your IP address and requested path. Noctium sends no project files, proof inputs or telemetry with these requests. To prepare early, run `noctium parameters fetch`. Noctium checks each length and SHA-256 before moving the temporary file into `$HOME/Library/Caches/noctium/parameters` and checks again before use. Redirects and changed files stop the command.

For an offline Mac, transfer the cache directory from a prepared machine, keeping the `dust/11` subdirectory. Run `noctium parameters import /path/to/parameters` and `noctium parameters check`. Import checks the same pins and replaces damaged files. Set `export NOCTIUM_OFFLINE=1` to forbid parameter downloads. A missing file stops the run by name. A complete cache needs no network for proofs.

Lean runs project code during builds. Start in an empty working directory.

```sh
export PATH="$HOME/noctium-macos-arm64/bin:$PATH"
noctium new Faucet
noctium test Faucet
cd Faucet
```

Repeat the `export` line in each new terminal, including your editor’s terminal. After `new`, run `noctium test Faucet`. Leave `Brief.json` until [review](audit.md). On page 8 you’ll choose who, if anyone, gets to replace the code used to check proofs.

The starter tracks a shared price, initially 5. `PASS build` means Lean built the project contract. The compiler emits files in a temporary directory. “Not a deployable contract bundle” means these files describe computations and state for local checks. Deployment needs more, including keys.

Read the three `PASS` lines in order. The unit test refuses an update based on a stale price. The property test tries 17 new prices. The “state machine” test carries the price through a change, a stale update and a retry. Expect `3 passed, 0 failed`, then `PASS compiled circuit replay (21 calls)`. Replay runs the recorded calls against compiled circuits. Both stages must pass. Neither generates a proof or runs a ledger.

The “Changed values” block is part of a normal run. Some changes produce another valid call. Read the [counts and reasons](testing.md#values-that-a-dishonest-prover-changes) before treating a difference as a failure.

The last three lines of the starter check the source API (`noctium_require_source_api`), the Midnight target (`noctium_require_target`) and the Lean version (`#guard`). Replacing the whole file drops those checks. For your own project, keep the three lines at the bottom of `Contract.lean`, after the last `end`.

Open `Faucet` in your editor. The owner example uses a second project and then returns to `Faucet`. Leave the files created by Lake, Lean’s build tool, and `lean-toolchain` in the project. Each page replaces the whole named file unless instructed to append. Stop on unexpected errors. Page 5 includes one deliberate failure.

1. [Spend from a reserve](first.md)
2. [Give each account a balance](state.md)
3. [Choose what becomes public](privacy.md)
4. [Refuse invalid claims and compile](checks.md)
5. [Test a sequence](testing.md), then try [An owner and a transfer](owner.md)
6. [Prove one rule](proof.md)
7. [Require a second contract](calls.md)
8. [Deploy on a disposable node](localnet.md)
9. [Hand over for review](audit.md)

Keep the [cheat sheet](cheat-sheet.md) or [Compact comparison](from-compact.md) nearby. Before choosing a contract design, check [what you cannot do yet](limits.md).
