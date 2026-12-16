# Complete ConfidentialToken bundle prerequisite

`WitnessContractTarget` requires authenticated bundles for all 16 exported
`ConfidentialToken` operations. The earlier funded mint pilot retained only
`registerWithKey` and `mint`. Those two bundles cannot create a complete
contract identity for a `WitnessExecution` current-state test.

For a local host-state check, run the following from the repository root.
The command creates a private directory under the shared checkout's
`build/experiments/`, generates all 16 bundles, runs both the bundle admission
test and the mint failure test, then removes the directory. The second test
checks the admitted host state after a failed mint. Each Rust report must
name exactly one passing test.

```sh
python3 -B scripts/proofs/replay-confidential-token-full-bundles.py --check-mint-failure
```

Add `--fetch-official-srs` to fetch missing parameters. For a separate
preflight without key generation, replace `--check-mint-failure` with
`--preflight-only`. Preflight checks fresh emission, circuit aliases and SRS
digests, then removes scratch.

The command emits the current Lean source, checks the 16 exported operation
names, and runs the pinned ZKIR 3.2.1 `mock-compile-many` size preflight. It
checks each required public parameter against the [official Midnight SRS
catalog](https://github.com/midnightntwrk/midnight-trusted-setup/blob/main/MIDNIGHT_SRS_CATALOG.md)
before native key generation. K16 is 12,583,300 bytes with SHA-256
`09c877216d6589b370263e18af40a030a901b41a7a7c37ef58c9901db41f05c6`.
The `--fetch-official-srs` switch downloads missing files from the catalog URL
and accepts them only after the pinned digest matches. Omit the switch for a
fully offline run against the verified local parameter cache.

The generator builds the current Noctium executable, then assembles and
verifies all 16 retained bundles with the same
source, metadata, compiler revision, target profile and ledger parameters.
It checks the aggregate retained payload against the runtime's 1 GiB limit,
then runs an opt-in Rust test through production `ContractBundleSet::new`.
The test rejects missing or duplicate operations, a crossed manifest pin,
a swapped verifier key, altered source bytes and a separately pinned bundle
with different source authority.

To keep a bundle set for another consumer, omit `--check-mint-failure`.
This runs the admission test alone and keeps the bundles and
`manifest-pins.json` under `build/experiments/confidential-token-full-bundles/`
in the shared checkout. Use `--output` to choose a fresh directory under
the shared build root. A failed run removes its owned output directory.

The generated pin file documents one local build. Review and distribute its
manifest digests through an independent channel before using the bundles as
release authority. The local tests cover bundle admission and, in the
temporary mode, host-state failure handling. Source-to-native preservation
and ledger finality need separate evidence.
