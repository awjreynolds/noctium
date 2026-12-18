# SDK operation coverage

The [offline reviewer](../../scripts/proofs/sdk-operation-coverage.py) joins
the [Lean inventory](../../scripts/proofs/SDKOperationRegistry.lean) to the
[ScalarWitness](proof-profiles.md#scalarwitnessclaim-development-profile),
[PairWitness](proof-profiles.md#pairwitnessclaim-development-profile),
[PairCallArguments](../../scripts/proofs/check-sdk-pair-arguments.py) and
[ConstructorPreflight.inspect](proof-profiles.md#constructorpreflightinspect-development-profile) proof records.
Every generated entrypoint and explicit constructor has a separate row.
`PairWitness.claim` and `PairCallArguments.claim` share `TypedWitness.pairRelation`.
Each has its own argument and return layout, proof declarations and export hashes.

## Reproduce the review

From the repository root, choose a new directory for the initial replay.
Keep `sdk-registry.json` and the ScalarWitness files `proof-profile.json`
and `proof-profile.md` at the top level. The reviewer expects the same two
filenames under `pair-witness/` for PairWitness, `pair-arguments/` for PairCallArguments
and `constructor-inspect/` for inspect.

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
pinned inventory, all six report files, local Lean sources, target profile
and each proof's operation and artifact identities. Only the fresh replay
rebuilds the artifacts and reruns Lean. Version 2 of the SDK coverage JSON
keys `reports` by fully qualified operation name. Each entry includes
the reviewed report digest in `sha256` and the complete report in `evidence`.
The individual proof records and policy names keep their own versions.

## Read the findings

The two SDK policies use the eight role names from the
[Foundation profile](../../profiles/foundation-source-v1.json). The Foundation
operation list and its 18 strict findings stay separate.

| Operations | Recorded evidence | Missing roles |
| --- | --- | ---: |
| TypedWitness.ScalarWitness.claim | Fixture identity, source functionality, successful source privacy, decoded soundness and completeness | 3 |
| TypedWitness.PairWitness.claim | Fixture identity, source functionality, successful source privacy, decoded soundness and completeness | 3 |
| TypedWitness.PairCallArguments.claim | Fixture identity, source functionality, successful source privacy, decoded soundness with caller-supplied argument alignment and decoded completeness | 3 |
| TypedWitness.PairCaller.forward | Fixture identity | 7 |
| ConstructorPreflight.inspect | Fixture identity, source functionality, all-outcome source privacy, decoded soundness and completeness | 3 |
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
allows the private request and reply to differ.

The [PairWitness decoded proofs](../../proofs/SDKPairWitnessOperation.lean)
use the [checked relation and Impact plan](../../proofs/SDKPairWitnessBridge.lean).
With the selected field modulus, typed private pairs and one prior UInt8 cell,
acceptance in the decoded model implies source success. Both the plan input
and the proposed write must equal `expected`. Each successful source call
admits a matching execution in the model. The reviewer checks separate model
and proof export hashes for each operation’s source and decoded roles.

The [PairCallArguments source proof](../../proofs/SDKPairArgumentsVerification.lean)
selects the request amount then flag as call arguments. Two private input
slots carry the provider reply. Success discloses `(expected, true)` and
returns `expected` as a UInt8.
The [decoded soundness proof](../../proofs/SDKPairArgumentsBridge.lean)
requires `HeaderMatches`. The caller must supply header values in the order
selected by the source. Completeness constructs a matching header from the
source request. The proof leaves commitment computation and caller linkage
open. The privacy observer excludes call arguments and commitments.

The three witness privacy proofs compare successful calls with the same public
input, starting ledger and context. They exclude failures and provider
traffic. Inspect covers errors too. Its public permission and both prior
ledger cells must agree. Applying the eight decoded proofs to Midnight assumes a trusted
Lean JSON reader and processor agreement with the decoded model. Each report
lists four open gates for policy review, processor agreement, host behavior
and deployment.

The six operations have sixteen development proofs and five fixture identities.
The 27 missing roles and sixteen open gates give 43 strict diagnostics.
Neither policy grants release approval.

Run `python3 -B tests/check-sdk-operation-coverage.py "$report"` to compare
both policies and formats. The tests exchange files, roles, model hashes and
proof hashes across operations. They reject reordered proof roles, changed
entrypoint indices, booleans or floats in integer fields and a missing or
misassigned `HeaderMatches` premise.
