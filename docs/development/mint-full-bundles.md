# Complete ConfidentialToken bundle prerequisite

`WitnessContractTarget` requires authenticated bundles for all 16 exported
`ConfidentialToken` operations. The earlier funded mint pilot retained only
`registerWithKey` and `mint`. Those two bundles cannot create a complete
contract identity for a `WitnessExecution` current-state test.

Run the local generator from the repository root:

```sh
python3 -B scripts/proofs/replay-confidential-token-full-bundles.py \
  --fetch-official-srs
```

Use `--preflight-only` to rebuild the current compiler, emit all operations,
check circuit aliases and SRS digests, then remove scratch without keygen.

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
with different source authority. Outputs remain under
`build/experiments/confidential-token-full-bundles/` for the following mint
failure/release test. Only the bundles and `manifest-pins.json` remain after a
successful run. A failed run removes its owned output directory.

The generated pin file documents one local build. Review and distribute its
manifest digests through an independent channel before using the bundles as
release authority. This package does not prove source-to-native preservation,
exercise a mint failure, or establish ledger finality. It supplies the missing
complete authenticated bundle set needed for that next test.
