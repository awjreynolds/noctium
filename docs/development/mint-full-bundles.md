# Complete ConfidentialToken bundle prerequisite

`WitnessContractTarget` requires authenticated bundles for all 16 exported
`ConfidentialToken` operations. The earlier funded mint pilot retained only
`registerWithKey` and `mint`. Those two bundles cannot create a complete
contract identity for a `WitnessExecution` current-state test.

For a local host-state check, run the following from the repository root.
The command creates a private directory under the shared checkout's
`build/experiments/`, generates all 16 bundles, runs both the bundle admission
test, the mint failure test and the staged installation test, then removes the
directory. The mint failure test checks the admitted host state after a failed
mint. The staged installation test deploys half of the operations, adds the
rest under a rotated authority and rejects a foreign key. Each Rust report
must name exactly one passing test.

```sh
python3 -B scripts/proofs/replay-confidential-token-full-bundles.py --check-mint-failure
```

The public parameters come from `build/verified-params`. Fetch the missing
files with
`python3 scripts/proving_parameters.py --fetch build/verified-params`. For a
separate preflight without key generation, replace `--check-mint-failure`
with `--preflight-only`. Preflight checks fresh emission, circuit aliases and SRS
digests, then removes scratch.

The command emits the current Lean source, checks the 16 exported operation
names, and runs the pinned ZKIR 4.0.0-rc.2 `mock-compile-many` size preflight. It
checks each required public parameter against the [official Midnight SRS
catalog](https://github.com/midnightntwrk/midnight-trusted-setup/blob/main/MIDNIGHT_SRS_CATALOG.md)
before native key generation. K16 is 12,583,300 bytes with SHA-256
`09c877216d6589b370263e18af40a030a901b41a7a7c37ef58c9901db41f05c6`.
The command itself downloads nothing.

The generator builds the current Noctium executable, then assembles and
verifies all 16 retained bundles with the same
source, metadata, compiler digest and target profile.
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

The pin file takes the digests of both keys from the key files in each bundle.
The bundle tool makes these keys from the circuit, and the bundle manifest must
name the same digests. This alone shows only that a bundle agrees with itself.

The command therefore makes the prover and verifier keys of all 16 circuits a
second time, with Midnight's reviewed ZKIR program, and the keys in each bundle
must have the same digests. If one differs, the command stops and names the
operation and both digests. Both programs use Midnight's published ZKIR code.
The comparison finds a wrong key or circuit in a bundle, or a mistake in our
bundle tool or its build. It does not check Midnight's key generation.

The generated pin file documents one local build. Review and distribute its
manifest digests through an independent channel before using the bundles as
release authority. The local tests cover bundle admission and, in the
temporary mode, host-state failure handling. Source-to-native preservation
and ledger finality need separate evidence.
