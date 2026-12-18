# SDK operation coverage

The [offline reviewer](../../scripts/proofs/sdk-operation-coverage.py) joins
the [Lean inventory](../../scripts/proofs/SDKOperationRegistry.lean) to the
[ScalarWitness proof record](proof-profiles.md#scalarwitnessclaim-development-profile).
Every generated entrypoint and explicit constructor has a separate row.
Two claims share `TypedWitness.pairRelation`. Neither inherits evidence
from the other.

## Reproduce the review

From the repository root, choose a new directory for the initial replay.
Keep `sdk-registry.json`, `proof-profile.json` and `proof-profile.md` together.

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
pinned inventory and both report hashes, local Lean sources, target profile
and each proof's artifact identities. Only the fresh replay rebuilds the
artifacts and reruns Lean.

## Read the findings

The two SDK policies use the eight role names from the
[Foundation profile](../../profiles/foundation-source-v1.json). The Foundation
operation list and its 18 strict findings stay separate.

| Operations | Recorded evidence | Missing roles |
| --- | --- | ---: |
| TypedWitness.ScalarWitness.claim | Fixture identity, source functionality, successful source privacy, decoded soundness and completeness | 3 |
| TypedWitness.PairWitness.claim, TypedWitness.PairCallArguments.claim, TypedWitness.PairCaller.forward and ConstructorPreflight.inspect | Fixture identity for each entrypoint | 28 |
| ConstructorPreflight.constructor | Schema, manifest, Impact plan and TypeScript binding hashes | 8 |

The registry checks the constructor initializer theorem. The constructor
row lists each Impact plan containing the initializer and each generated
binding containing the constructor input codec. For example,
`ConstructorPreflight.inspect.ts` encodes the `seedValue` argument.
These hashes identify the files. All eight constructor obligations stay open.

The four ScalarWitness proofs link to their declarations, propositions,
assumptions and model digests in the attached proof record. Source privacy
covers successful calls with the same public input, state and context.
The native model assumes correspondence between the decoded instructions
and Midnight. Four further gates cover policy review, processor agreement,
host behavior and deployment. Together with the 39 missing roles these
give 43 diagnostics. Neither policy grants release approval.

Run `python3 -B tests/check-sdk-operation-coverage.py "$report"` to compare
both policies and formats and exercise missing, repeated, crossed and altered
inputs against disposable copies.
