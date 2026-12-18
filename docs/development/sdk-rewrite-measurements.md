# SDK rewrite measurements

On 2026-12-18, the five SDK entrypoints produced identical circuit and
Impact bytes in both production modes. Their measured sizes also matched.
Comparison reuse removed 12 rows at K7 from a separate control,
`BoundedScalars.apply`. Neither timing run showed a paired median speedup.

## Reproduce the size comparison

Run from the repository root with the existing local ZKIR build.

```bash
source scripts/noctium-dev-env.sh
bash scripts/proofs/replay-sdk-rewrites.sh "$NOCTIUM_CHECKOUT/build/experiments/1608-zkir"
```

Omit the tool directory for the compiler and Lean checks alone. The
[replay](../../scripts/proofs/replay-sdk-rewrites.sh) compiles with
`rangeAndAssertions` by default and `includingComparisons` under
`--dedup-range-checks`. The two SDK inventories each contain 27 pinned files.
The [Lean check](../../scripts/proofs/SDKRewrites.lean) reconstructs each
entrypoint's Impact and ZKIR bytes in both modes. The embedded constructor
has no standalone circuit to size.

The [native sizer](../../scripts/proofs/check-sdk-rewrite-cost.py) runs
`zkir mock-compile` separately on each text file in a clean directory.
Rows come from the tool's model. Byte counts include the emitted text
and its newly generated binary sidecar. The default pin identifies one
macOS ARM64 binary, SHA-256
`79af7ed59269715ffdba3f356c986c8b89dda813607ca1d6c9d16997dffe81bc`.
For another build, pass `--sizer-sha256` followed by an independently
reviewed digest. The [3.2.1 profile](../../profiles/midnight-ledger-9-zkir-3.2.1-target.json)
selects revision `7a51b3385bbf4bce3604df87a7c70867c9ab43c0`, whose CLI
reports `midnight-zkir 3.2.0`.

| SDK entrypoint, both modes | K | Rows | .zkir bytes | .bzkir bytes |
| --- | ---: | ---: | ---: | ---: |
| TypedWitness.ScalarWitness.claim | 7 | 80 | 2,745 | 939 |
| TypedWitness.PairWitness.claim | 7 | 86 | 3,076 | 1,011 |
| TypedWitness.PairCallArguments.claim | 7 | 108 | 3,011 | 1,025 |
| TypedWitness.PairCaller.forward | 8 | 234 | 6,197 | 2,037 |
| ConstructorPreflight.inspect | 7 | 78 | 2,610 | 1,151 |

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
contains 35 instructions. The compiler manifest and Impact bytes match.

| BoundedScalars.apply | K | Rows | .zkir bytes | .bzkir bytes | less_than | copy |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Baseline | 7 | 119 | 3,048 | 1,087 | 5 | 0 |
| With comparison reuse | 7 | 107 | 2,990 | 1,069 | 3 | 2 |

These counts describe the control alone. No row savings transfer to the
five SDK entries. The [existing certificate](../../scripts/proofs/BoundedScalarsCost.lean)
addresses the satisfying relation for the changed control.

## BoundedScalars timing

Both local runs used macOS 26.7.3 ARM64, Rust 1.100.0, the locked
`zkir-321` test profile and the official K7 parameters. The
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

All 42 proofs per run verified against the same ordered statement,
SHA-256 `de2581236f18a02a86d50e51fe3c3aee11f25d6a184cd4de8006c121dc5e7d54`.
Each child rejected a changed public field, an incorrect expected result
of 509 and a stale total. The local log validator checks the test outcome,
input and key digests, pair order, warmups, proof flags, units and positive
measurements. The validator trusts the local harness and clock. Separate mutation
tests refused swapped or repeated modes, altered circuit bytes, an extra
sidecar, an altered Impact file and malformed timing records.

## Repeat the timed control

Run this block in Bash from the repository root with the pinned Lean
toolchain, cached Cargo dependencies and local K7 parameters. The command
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
target=profiles/midnight-ledger-9-zkir-3.2.1-target.json
compiler=(.lake/build/bin/noctium compile examples/BoundedScalars.lean --target "$target" --emit ledger)
"${compiler[@]}" --output "$work/bs-baseline"
"${compiler[@]}" --dedup-range-checks --output "$work/bs-optimized"

export NOCTIUM_BOUNDED_SCALARS_COST_DIR="$work"
export NOCTIUM_BOUNDED_SCALARS_PROOF_SRS="$NOCTIUM_CHECKOUT/build/verified-params/ledger-9-zkir-321/bls_midnight_2p7"
cargo +1.100.0 test --offline --locked --manifest-path runtime/Cargo.toml \
  --no-default-features --features zkir-321 --test bounded_scalars_cost \
  --no-run --message-format=json-render-diagnostics > "$work/build.jsonl"
test_bin=$(python3 -c '
import json, sys
[path] = [row["executable"] for row in map(json.loads, sys.stdin)
          if row.get("executable") and row["target"]["name"] == "bounded_scalars_cost"]
print(path)
' < "$work/build.jsonl")
(cd "$work" && "$test_bin" measure_cost --ignored --exact --nocapture --test-threads=1) > "$work/cost.log"
python3 -B scripts/proofs/check-sdk-rewrite-modes.py "$work" \
  "$NOCTIUM_CHECKOUT/build/experiments/1608-zkir" --timings "$work/cost.log"
)
```
