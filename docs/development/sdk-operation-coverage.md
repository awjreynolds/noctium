# SDK operation coverage

The [offline reviewer](../../scripts/proofs/sdk-operation-coverage.py) joins
the [Lean inventory](../../scripts/proofs/SDKOperationRegistry.lean) to both
[ScalarWitness](proof-profiles.md#scalarwitnessclaim-development-profile)
and [PairWitness](../../scripts/proofs/check-sdk-pair.py) proof records.
Every generated entrypoint and explicit constructor has a separate row.
`PairWitness.claim` and `PairCallArguments.claim` share `TypedWitness.pairRelation`.
The source proofs cover only `PairWitness.claim`.

## Reproduce the review

From the repository root, choose a new directory for the initial replay.
Keep `sdk-registry.json` and the ScalarWitness files `proof-profile.json`
and `proof-profile.md` at the top level. The reviewer also requires both
PairWitness report files under `pair-witness/` with the same filenames.

```sh
report=build/experiments/sdk-coverage-replay
bash scripts/proofs/replay-sdk-scalar.sh "$report"
```

The following commands use only local files. The first two print the same
review in different formats. The final command lists each missing requirement
and repair on standard error and exits 1 with the current evidence.

```sh
python3 -B scripts/proofs/sdk-operation-coverage.py "$report" --policy sdk-development-v1
python3 -B scripts/proofs/sdk-operation-coverage.py "$report" --policy sdk-development-v1 --format markdown
python3 -B scripts/proofs/sdk-operation-coverage.py "$report" --policy sdk-strict-v1
```

Both policies reject invalid inputs with exit 2. The reviewer checks the
pinned inventory, all four report files, local Lean sources, target profile
and each proof's operation and artifact identities. Only the fresh replay
rebuilds the artifacts and reruns Lean. The JSON fields `evidence` and
`recordSha256` describe ScalarWitness. The fields `pairEvidence` and
`pairRecordSha256` describe PairWitness.

## Read the findings

The two SDK policies use the eight role names from the
[Foundation profile](../../profiles/foundation-source-v1.json). The Foundation
operation list and its 18 strict findings stay separate.

| Operations | Recorded evidence | Missing roles |
| --- | --- | ---: |
| TypedWitness.ScalarWitness.claim | Fixture identity, source functionality, successful source privacy, decoded soundness and completeness | 3 |
| TypedWitness.PairWitness.claim | Fixture identity, source functionality and successful source privacy | 5 |
| TypedWitness.PairCallArguments.claim, TypedWitness.PairCaller.forward and ConstructorPreflight.inspect | Fixture identity for each entrypoint | 21 |
| ConstructorPreflight.constructor | Schema, manifest, Impact plan and TypeScript binding hashes | 8 |

The registry checks the constructor initializer theorem. The constructor
row lists each Impact plan containing the initializer and each generated
binding containing the constructor input codec. For example,
`ConstructorPreflight.inspect.ts` encodes the `seedValue` argument.
These hashes identify the files. All eight constructor obligations stay open.

The [PairWitness source proofs](../../proofs/SDKPairWitnessVerification.lean)
show a typed call succeeds exactly when the reply amount equals `expected`
and the reply flag is true. Success returns `(expected, true)` and writes
`expected` to `total`. The [policy](../../proofs/SDKPairWitnessPolicy.lean)
allows the private request and reply to differ. Native soundness and
completeness for this operation stay open.

Both source privacy proofs compare successful calls with the same public
input, starting ledger and context. They exclude failures and provider
traffic. The two additional ScalarWitness proofs assume correspondence
between decoded instructions and Midnight. Each report lists four open
gates for policy review, processor agreement, host behavior and deployment.
The 37 missing roles and eight open gates give 45 strict diagnostics.
Neither policy grants release approval.

Run `python3 -B tests/check-sdk-operation-coverage.py "$report"` to compare
both policies and formats and exercise missing, repeated, crossed and altered
inputs against disposable copies.
