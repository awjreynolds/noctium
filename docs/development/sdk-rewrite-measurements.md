# SDK rewrite measurements

> Current qualification needs evidence from R6-i, R6-k. See the [pending records](../compatibility/pending-evidence.json) before using the historical results.

On 2026-12-26, the five SDK entrypoints produced identical circuit and
Impact bytes in both production modes. Their measured sizes also matched.
Comparison reuse removed 12 rows at K9 from a separate control,
`BoundedScalars.apply`. Neither historical timing run showed a paired median speedup.

## Reproduce the size comparison

Run from the repository root. The second command downloads the `zkir-v4`
program that Midnight publishes with compactc and checks it.

```bash
source scripts/noctium-dev-env.sh
python3 scripts/zkir/published_tool.py "$NOCTIUM_CHECKOUT/build/published"
bash scripts/proofs/replay-sdk-rewrites.sh "$NOCTIUM_CHECKOUT/build/published/zkir-v4"
```

Omit the program for the compiler and Lean checks alone. The
[replay](../../scripts/proofs/replay-sdk-rewrites.sh) compiles with
`rangeAndAssertions` by default and `includingComparisons` under
`--dedup-range-checks`. The two SDK inventories each contain 27 pinned files.
The [Lean check](../../scripts/proofs/SDKRewrites.lean) reconstructs each
entrypoint's Impact and ZKIR bytes in both modes. The embedded constructor
has no standalone circuit to size.

The [sizing script](../../scripts/proofs/check-sdk-rewrite-cost.py) runs
`zkir mock-compile` separately on each text file in a clean directory.
Rows come from the tool's model. Byte counts include the emitted text
and its newly generated binary sidecar. The script accepts only the published
program. `midnight-releases.json` holds its SHA-256 for each platform.

K is the size of the circuit, as `mock-compile` prints it. The keys can be
larger: ZKIR 4.0.0-rc.2 makes K9 keys for every smaller circuit.

| SDK entrypoint, both modes | K | Rows | .zkir bytes | .bzkir bytes |
| --- | ---: | ---: | ---: | ---: |
| TypedWitness.ScalarWitness.claim | 7 | 57 | 2,583 | 814 |
| TypedWitness.PairWitness.claim | 7 | 57 | 2,914 | 886 |
| TypedWitness.PairCallArguments.claim | 7 | 79 | 2,849 | 900 |
| TypedWitness.PairCaller.forward | 8 | 137 | 6,114 | 1,975 |
| ConstructorPreflight.inspect | 6 | 40 | 2,128 | 774 |

## What the compiler proves

The [structural proof](../../proofs/SDKComparisonCost.lean) covers any
entrypoint accepted by both lowerings. The pass preserves instruction
count and retains each recognized comparison key once, in first-occurrence
order. A key includes both operands in order and the comparison width.
Every duplicate adds one copy to the existing copies.

For additive natural-number prices, suppose each replacement saves at
least `discount`. Then the rewritten cost plus `duplicates × discount`
is at most the original cost. The [driver](../../scripts/proofs/SDKComparisonCost.lean)
checks both lowerings for six operations. Its controls include expensive
copies, reversed operands, changed widths and a wrong copy source with
unchanged counts. This bound does not predict synthesized rows, gas or
proof time.

## How the replay distinguishes the modes

Identical SDK bytes alone leave a missing optimization flag undetected.
The [mode check](../../scripts/proofs/check-sdk-rewrite-modes.py) also
requires two distinct pinned outputs for [BoundedScalars](../../examples/BoundedScalars.lean).
Only instructions 12 and 16 change, counting from zero. Both repeated
comparisons become copies of `%v2` from instruction 10. Each circuit still
contains 35 instructions. The two compiler manifests differ. The Impact bytes match.

| BoundedScalars.apply | K | Rows | .zkir bytes | .bzkir bytes | less_than | copy |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Baseline | 9 | 91 | 2,726 | 836 | 5 | 0 |
| With comparison reuse | 9 | 79 | 2,668 | 818 | 3 | 2 |

These counts describe the control alone. No row savings transfer to the
five SDK entries. The [existing certificate](../../scripts/proofs/BoundedScalarsCost.lean)
addresses the satisfying relation for the changed control.

## Historical BoundedScalars timing

Both local runs used macOS 26.7.3 ARM64, Rust 1.100.0, the locked
`zkir-321` test profile and the official K7 parameters of ZKIR 3.2.1. The
[measurement harness](../../runtime/tests/bounded_scalars_cost.rs)
used `left = right = 255`, `expected = 510` and initial `total = 0`.
Each run generated one key pair per circuit, ran a warmup proof for each
and measured 20 pairs in fresh processes. Pair order alternated. Only the
native `prove` call contributed to elapsed time. Peak resident memory
covers the whole child process, including preparation and verification.

| Run | Baseline median ms | Reuse median ms | Median paired ratio | Faster with reuse | Median peak RSS, baseline / reuse (bytes) |
| --- | ---: | ---: | ---: | ---: | ---: |
| First | 42.272 | 44.611 | 1.0399 | 5 of 20 | 21,749,760 / 21,807,104 |
| Command replay | 37.734 | 37.070 | 1.0097 | 8 of 20 | 21,905,408 / 21,872,640 |

The paired ratio divides each reuse duration by its corresponding baseline
duration before taking the median. Separate column medians discard the
pairing. The first measured pair took 192.761 ms and 427.813 ms in the
first run. Both observations stayed in the sample. Host load varied.
These results support neither a general speedup nor a general slowdown.
They exclude key generation time, deployment costs and ledger execution.

All 42 proofs per run verified against the same ordered statement.
Each child rejected a changed public field, an incorrect expected result
of 509 and a stale total. The local log validator checks the test outcome,
input and key digests, pair order, warmups, proof flags, units and positive
measurements. The validator trusts the local harness and clock. Separate mutation
tests refused swapped or repeated modes, altered circuit bytes, an extra
sidecar, an altered Impact file and malformed timing records.

## Repeat the timed control

Run this block in Bash from the repository root with the pinned Lean
toolchain, cached Cargo dependencies and local K9 parameters. The command
prints the summary and deletes the temporary log and generated keys.

```bash
(
set -euo pipefail
umask 077
source scripts/noctium-dev-env.sh
lake build noctium
mkdir -p build/experiments
work=$(mktemp -d "$PWD/build/experiments/bs-timing.XXXXXX")
trap 'rm -rf -- "$work"' EXIT
target=profiles/midnight-ledger-10-zkir-4.0.0-rc.2-target.json
compiler=(.lake/build/bin/noctium compile examples/BoundedScalars.lean --target "$target" --emit ledger)
"${compiler[@]}" --output "$work/bs-baseline"
"${compiler[@]}" --dedup-range-checks --output "$work/bs-optimized"

export NOCTIUM_BOUNDED_SCALARS_COST_DIR="$work"
export NOCTIUM_BOUNDED_SCALARS_PROOF_SRS="$NOCTIUM_CHECKOUT/build/verified-params/bls_midnight_2p9"
cargo +1.100.0 test --offline --locked --manifest-path runtime/Cargo.toml \
  --test bounded_scalars_cost \
  --no-run --message-format=json-render-diagnostics > "$work/build.jsonl"
test_bin=$(python3 -c '
import json, sys
[path] = [row["executable"] for row in map(json.loads, sys.stdin)
          if row.get("executable") and row["target"]["name"] == "bounded_scalars_cost"]
print(path)
' < "$work/build.jsonl")
(cd "$work" && "$test_bin" measure_cost --ignored --exact --nocapture --test-threads=1) > "$work/cost.log"
python3 -B scripts/proofs/check-sdk-rewrite-modes.py "$work" \
  "$NOCTIUM_CHECKOUT/build/published/zkir-v4" --timings "$work/cost.log"
)
```
