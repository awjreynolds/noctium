# Build a token for Midnight

Start with [From Solidity](from-solidity.md) for a line-by-line comparison. The installed tools cover local checks, optional deployment on a disposable Docker node and a report for review.

Midnight records public state on a shared ledger. A caller supplies inputs and proves the contract rules hold. The ledger checks the proof. A private input stays with the party making the proof.

Noctium lets you write those rules in a Lean file. You’ll build a faucet with 100 test tokens. Each account number gets one claim. These balances belong to your contract. Anyone chooses the account and the amount. Never put funds behind this example.

## The target profile

This release targets Midnight’s local development network only. The ledger version is 10.1.0.0-rc.2. The proof circuit format (ZKIR) is 4.0.0-rc.2. You need no wallet or node to finish the code.

On an Apple silicon Mac, get the complete `build/noctium-macos-arm64` directory from a trusted builder or [build the release in a checkout](../../scripts/release/local-install.md). Keep these guide pages open separately. The release omits them. Copy the whole directory to `$HOME/noctium-macos-arm64`. The local checksums have no signature. Lean runs project code during builds. Start in an empty directory.

```sh
export PATH="$HOME/noctium-macos-arm64/bin:$PATH"
noctium new Faucet
noctium test Faucet
cd Faucet
```

Repeat the `export` line in each new terminal, including your editor’s terminal. After `new`, run `noctium test Faucet`. Leave `Brief.json` until [review](audit.md). On page 8 you’ll choose who, if anyone, gets to replace the code used to check proofs.

The starter tracks a shared price, initially 5. `PASS build` means Lean built the project contract. The compiler emits files in a temporary directory. “Not a deployable contract bundle” means these files describe computations and state for local checks. Deployment needs more, including keys.

Read the three `PASS` lines in order. The unit test refuses an update based on a stale price. The property test tries 17 new prices. The “state machine” test carries the price through a change, a stale update and a retry. Expect `3 passed, 0 failed`, then `PASS compiled circuit replay (21 calls)`. Replay runs the recorded calls against compiled circuits. Both stages must pass. Neither generates a proof or runs a ledger.

Open `Faucet` in your editor. Stay there for the rest of the guide. Leave the files created by Lake, Lean’s build tool, and `lean-toolchain` in the project. Each page replaces the whole named file unless instructed to append. Stop on unexpected errors. Page 5 includes one deliberate failure.

1. [Spend from a reserve](first.md)
2. [Give each account a balance](state.md)
3. [Choose what becomes public](privacy.md)
4. [Refuse invalid claims and compile](checks.md)
5. [Test a sequence](testing.md)
6. [Prove one rule](proof.md)
7. [Require a second contract](calls.md)
8. [Deploy on a disposable node](localnet.md)
9. [Hand over for review](audit.md)

Keep the [cheat sheet](cheat-sheet.md) or [Compact comparison](from-compact.md) nearby.
