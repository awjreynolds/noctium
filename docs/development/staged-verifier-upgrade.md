# Upgrading a contract after a call

The [retained development run](sdk-staged-upgrade.json) records five
finalized transactions at one address. The K6 deployment uses the
[prior and replacement sources](../../tests/verifier-maintenance).
Only the verifier for `updateValue` changes. The verifier for `readValue`
and the empty balance stay fixed.

| Block | Action | Saved value | Maintenance counter | Owner |
| ---: | --- | ---: | ---: | --- |
| 5 | Deploy | 0 | 0 | Original |
| 8 | Call prior verifier | 14 | 0 | Original |
| 11 | Replace verifier | 14 | 1 | Original |
| 14 | Call successor | 15 | 1 | Original |
| 17 | Lock | 15 | 2 | Empty committee |

The [native runner](../../runtime/src/localnet/staged_upgrade_test.rs)
compares the admitted data with the plan and checks each maintenance
transition. The [replay](../../scripts/proofs/replay-staged-upgrade.py)
checks the chain at inclusion and finalization before disposable node
cleanup. The [WASM reader](../../scripts/zkir/check-staged-upgrade.mjs)
decodes the serialized states independently, checks canonical bytes,
both verifier digests, the authority, balance and the saved cell.

## Check the retained record

Run from the repository root with Python 3.11+ and Node 24.
Use the pinned dependencies in `scripts/zkir`. The Python command checks
the file digest and receipt relationships. The Node command checks state
semantics. Neither command starts a ledger.

```sh
python3 -B scripts/proofs/replay-staged-upgrade.py --check
python3 -B tests/test_staged_upgrade.py
python3 -B tests/test_verifier_maintenance_bundles.py
npm ci --prefix scripts/zkir --ignore-scripts
node scripts/zkir/check-staged-upgrade.mjs docs/development/sdk-staged-upgrade.json
```

## Reproduce on a fresh development ledger

Use a checkout with the historical ABI revision in Git, built Lean
`noctium` and debug `noctium-bundle` executables, cached ZKIR 3.2.1
under `build/experiments/1608-zkir`, the K6 parameters and the
[development funding cache](typescript-sdk-replay.md#run-the-check).
The builder verifies the historical ABI, source, toolchain, verifier
and manifest digests against the [maintenance record](../compatibility/native-observations.json).
Choose a new bundle destination. Docker and loopback port 39944 are required.

```sh
source scripts/noctium-dev-env.sh
mkdir -p build/experiments
work=$(mktemp -d "$PWD/build/experiments/staged-upgrade.XXXXXX")
bash scripts/proofs/build-verifier-maintenance-bundles.sh "$work/bundles"
python3 -B scripts/proofs/replay-staged-upgrade.py --live "$work/bundles" > "$work/report.json"
node scripts/zkir/check-staged-upgrade.mjs "$work/report.json"
```

For the in-memory checks, prefix each of the three assignments printed
by the builder with `export ` and run those lines in the same shell before
running the following command.

```sh
cargo +1.100.0 test --locked --offline --manifest-path runtime/Cargo.toml \
  --no-default-features --features zkir-321,localnet --lib \
  ir_maintenance::tests::sequence -- --include-ignored
```

The explicit staged call accepts the pinned prior or successor bundle
only at its corresponding authority and operation revision. Both use
the same proof parameters. Changed roots must be valid mutable scalar
cells. Sealed data and other storage stay fixed. The ordinary call path
requires a locked contract. A final lock after rotation checks the current
signer and the complete successor operation set. This development example
does not establish schema migration or crash recovery during maintenance.
