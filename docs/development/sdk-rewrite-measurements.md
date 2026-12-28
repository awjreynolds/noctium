# SDK default artifact checks

> Some results on this page are not confirmed for the current target, Ledger 10.1.0.0-rc.2 with ZKIR 4.0.0-rc.2. They were recorded with an earlier compiler build or an earlier Midnight version, or still need a review. The version of a result is known only where the page names it. The [open list](../compatibility/pending-evidence.json) names each one.

The compiler no longer emits a second relation. The paired timing,
row savings and byte equality results therefore do not qualify the
release build.

## Reproduce the size check

Run from the repository root. The second command downloads the `zkir-v4`
program that Midnight publishes with compactc and checks it.

```bash
source scripts/noctium-dev-env.sh
python3 scripts/zkir/published_tool.py "$NOCTIUM_CHECKOUT/build/published"
bash scripts/proofs/replay-sdk-rewrites.sh "$NOCTIUM_CHECKOUT/build/published/zkir-v4"
```

The [replay](../../scripts/proofs/replay-sdk-rewrites.sh) checks the
default inventory against the registry. The [Lean reader](../../scripts/proofs/SDKRewrites.lean)
reconstructs the Impact and ZKIR bytes of the five selected operations.
For each operation the reader must reject either file truncated by one byte.
The embedded constructor has no standalone circuit.

The [sizing script](../../scripts/proofs/check-sdk-rewrite-cost.py) runs
`zkir mock-compile` separately on each text file in a clean directory.
Rows come from the tool's model. Byte counts include the emitted text
and its newly generated binary sidecar. The script accepts only the published
program. `midnight-releases.json` holds its SHA-256 for each platform.

K is the size of the circuit, as `mock-compile` prints it. The keys can be
larger: ZKIR 4.0.0-rc.2 makes K9 keys for every smaller circuit.

The [BoundedScalars control](bounded-scalars-policy.md#local-proving-cost-measurement)
checks the pinned default relation. To validate its timing log, run
`python3 -B scripts/proofs/check-sdk-rewrite-modes.py "$ARTIFACT_PARENT" --timings "$COST_LOG"`.
The reader requires 21 verified trials in order and excludes the warmup
from both medians.
