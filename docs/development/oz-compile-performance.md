# OpenZeppelin confidential-token compilation benchmark

This page holds dated results for older revisions. The commands that reproduce them are not kept
up to date.

The compile times and circuit sizes come from the [machine-readable record](oz-compile-performance.json).
The matched totalSupply, sweep and transfer sections link their own records.
The compile times and circuit sizes used ZKIR 3.2.1 and Compact 0.36.1 on 18 and 19 November 2026. They
describe those revisions. This page has no measurement of the current target.
[ZKIR optimization readiness](zkir-optimization-readiness.md) lists the replays that
print current circuit sizes.

The builds use different contract interfaces, state paths and artifact sets. Noctium ran with range deduplication and emitted ledger and witness artifacts with zero SDK bindings. Compact ran with `--skip-zk`. Both excluded key generation and proving.

![Noctium and Compact compilation time and per-entrypoint circuit K and rows](../assets/noctium-performance.png)

| Source compiler | Three alternating runs (s) | Median (s) | Files | Total bytes | ZKIR bytes |
| --- | ---: | ---: | ---: | ---: | ---: |
| Noctium development build | 4.166 / 3.675 / 3.694 | 3.69 | 53 | 2,596,304 | 304,477 |
| Compact 0.36.1 | 0.290 / 0.276 / 0.285 | 0.285 | 20 | 517,229 | 167,669 |

Each run used a fresh process, a fresh output directory and warm dependencies on the same Apple M3 Max with 48 GiB RAM. Each compiler reproduced its output bytes across its three runs. The Noctium compiler was a development build with uncommitted changes. The record holds the revision and the digests of the source and executables. Noctium emits 16 ledger relations. Compact emits 15 and implements `computeAccountId` in JavaScript. Noctium's circuit for `computeAccountId` measured K13 and 1,993 rows.

| Entrypoint | Noctium K | Noctium rows | Compact K | Compact rows | Row difference |
| --- | ---: | ---: | ---: | ---: | ---: |
| `_move` | 16 | 38,621 | 16 | 37,994 | +627 |
| `allowance` | 9 | 464 | 9 | 435 | +29 |
| `approve` | 16 | 37,856 | 16 | 38,349 | -493 |
| `balanceOf` | 8 | 228 | 10 | 901 | -673 |
| `burn` | 14 | 14,645 | 14 | 13,825 | +820 |
| `burnFrom` | 16 | 37,739 | 16 | 38,294 | -555 |
| `clearMemos` | 13 | 6,681 | 13 | 6,573 | +108 |
| `isRegistered` | 7 | 120 | 8 | 129 | -9 |
| `mint` | 15 | 24,978 | 15 | 25,140 | -162 |
| `pendingOf` | 8 | 228 | 10 | 901 | -673 |
| `registerWithKey` | 13 | 6,687 | 13 | 7,540 | -853 |
| `sweep` | 13 | 6,832 | 13 | 7,287 | -455 |
| `totalSupply` | 7 | 66 | 6 | 34 | +32 |
| `transfer` | 16 | 38,629 | 16 | 38,002 | +627 |
| `transferFrom` | 16 | 61,110 | 16 | 62,483 | -1,373 |

The pinned ZKIR 3.2.1 sizing tool measured every relation. Of the 15 pairings by name, Noctium used fewer rows in 9 and more in 6. Its K was lower in 3, equal in 11, and higher in 1.

## Earlier source compilation

| Compiler output | Three source runs (s) | Median (s) |
| --- | ---: | ---: |
| Noctium ledger and witness, minified plans | 4.57 / 4.45 / 4.45 | 4.45 |
| Noctium ledger and witness, plan digests | 6.00 / 4.59 / 4.58 | 4.59 |
| Noctium ledger and witness, paired baseline | 4.873 / 4.647 / 4.588 | 4.647 |
| Compact 0.36.1 with `--skip-zk` | 0.274 / 0.286 / 0.274 | 0.274 |

The three Noctium rows are from different compiler revisions. Later versions write
a plan digest in the manifest in place of the whole plan, and then minified plans.

| Compiler output | Output files | Total bytes | ZKIR bytes |
| --- | ---: | ---: | ---: |
| Noctium ledger and witness, minified plans | 53 | 3,707,277 | 704,238 |
| Noctium ledger and witness, plan digests | 53 | 4,542,348 | 758,817 |
| Noctium ledger and witness, paired baseline | 53 | 5,805,683 | 758,817 |
| Compact 0.36.1 with `--skip-zk` | 20 | 518,022 | 167,669 |

Byte counts use the files emitted before sizing. [Artifact verification](portable-artifacts.md)

The oldest sample ran the two compilers on the same machine:

| Compiler | Three runs (seconds) | Median | Peak observed RSS |
| --- | --- | --- | --- |
| Noctium `adbc42c`, Lean 4.35.0 | 61.350 / 61.811 / 62.504 | 61.811 s | 1.50 GiB |
| Compact 0.36.1, `--skip-zk` | 0.277 / 0.255 / 0.255 | 0.255 s | 0.260 GiB |

Noctium emitted 16 entrypoint relations and 13 helper relations in that sample. This is not a proven semantic or ABI equivalence benchmark.

## What the timing includes

The token source declares no contract theorems. Neither timed command generates cryptographic ZK proofs or keys. Lean theorem checking and transaction ZK proof generation are separate operations. This benchmark does not establish functional correctness of the contract or compiler.

The CLI loads the native shared library built by Lake when Lake reports a current
artifact. The interpreter handles missing and stale builds. Both paths use the same
source elaboration and compiler checks. [CLI frontend](../../Noctium/Cli.lean)

## Contract size and functionality

The [Noctium port](../../examples/openzeppelin/ConfidentialToken.lean) contains 1,013 physical lines, 967 nonblank lines excluding full-line comments, 16 entrypoints, 12 public state slots, two private cells and 13 witness/circuit definitions. These source counts exclude imported compiler/library implementation.

The exact [OpenZeppelin wrapper](https://github.com/OpenZeppelin/compact-contracts/blob/f85f1a23685c6bbedfc8c2589ae3aa128aff7c46/contracts/test/integration/_mocks/ComposedConfidentialFungibleTokenPublicSupply.compact) contains 144 lines and imports the 1,512-line [token module](https://github.com/OpenZeppelin/compact-contracts/blob/f85f1a23685c6bbedfc8c2589ae3aa128aff7c46/contracts/src/token/ConfidentialFungibleToken.compact), the public-supply extension and crypto helpers. Comparing only the 144-line wrapper with the full Lean file would misrepresent source size.

The workload includes ElGamal encrypted balances on Jubjub, pending credits, ECDH memos, account/key registration, transfers, sweeping, mint/burn, delegated escrow spending, allowances, counters, nested maps/lists and private wallet witnesses.

## Native circuit sizes

These sizes come from the paired baseline of 19 November 2026. Both artifact sets were sized with ZKIR 3.2.1, revision `7a51b3385bbf4bce3604df87a7c70867c9ab43c0`. Sizing uses `mock-compile`, which builds the circuit model without generating keys or proofs.

K and rows describe each circuit. The table groups relations by entrypoint name and uses Noctium's range-deduplicated export. Δ rows and Δ % use Compact as the baseline. Noctium uses fewer rows for seven names and more for eight. Its K is lower for three and higher for one.

| Entrypoint | Noctium K | Noctium rows | Compact K | Compact rows | Δ rows | Δ % |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| `registerWithKey` | 13 | 6,929 | 13 | 7,540 | -611 | -8.1% |
| `mint` | 15 | 25,230 | 15 | 25,140 | +90 | +0.4% |
| `sweep` | 13 | 7,073 | 13 | 7,287 | -214 | -2.9% |
| `transfer` | 16 | 39,113 | 16 | 38,002 | +1,111 | +2.9% |
| `_move` | 16 | 39,105 | 16 | 37,994 | +1,111 | +2.9% |
| `burn` | 14 | 15,017 | 14 | 13,825 | +1,192 | +8.6% |
| `clearMemos` | 13 | 6,921 | 13 | 6,573 | +348 | +5.3% |
| `totalSupply` | 7 | 66 | 6 | 34 | +32 | +94.1% |
| `isRegistered` | 7 | 120 | 8 | 129 | -9 | -7.0% |
| `balanceOf` | 9 | 264 | 10 | 901 | -637 | -70.7% |
| `pendingOf` | 9 | 264 | 10 | 901 | -637 | -70.7% |
| `computeAccountId` | 13 | 2,083 | Pure JS | n/a | n/a | n/a |
| `approve` | 16 | 38,403 | 16 | 38,349 | +54 | +0.1% |
| `allowance` | 9 | 504 | 9 | 435 | +69 | +15.9% |
| `transferFrom` | 16 | 61,798 | 16 | 62,483 | -685 | -1.1% |
| `burnFrom` | 16 | 38,248 | 16 | 38,294 | -46 | -0.1% |

The record also keeps the sizes and instruction counts of the oldest sample, without range deduplication. Circuit sizing excludes proving latency.

The supply cell stores one 16-byte atom. `--ledger-read-bound OpenZeppelinPort.ConfidentialToken.totalSupply` removes the 128-bit range check on the value that the entrypoint reads from it.

The [UInt128 transcript proof](../../proofs/LedgerReadTranscript.lean)
uses the exact group position retained by the lowering. Given an authenticated
Popeq with one 16-byte atom, Lean derives the witness bound and proves
equivalent satisfaction for the strict and optimized relations. The proof
requires the observed field value to equal the little-endian byte value
before reduction. The local replay checks fresh UInt128 artifacts and
the maximum UInt128 value. It also checks rejection of a changed group
position, width or value. Run `bash scripts/proofs/replay-ledger-read-transcript.sh`.

## Matched totalSupply on the 16-byte supply cell

| Artifact | K | Synthesis rows |
| --- | ---: | ---: |
| Noctium read-bound export | 6 | 34 |
| Pinned OpenZeppelin Compact wrapper | 6 | 34 |

Both generated interfaces take zero user inputs and return a UInt128. The
read returned 0 after initialization and 10 after registration and a mint of
10. The supply cells use one 16-byte FAB atom. The runtime checks verified
each read preserves its full state frame. Both ZKIR relations expose one
BLS12-381 scalar output. [Matched observations and executable hashes](oz-total-supply-comparison.json)

The Noctium build uses the `--ledger-read-bound` export. The two contracts place
supply in different state slots and take different mint arguments. Compact presents a bigint
and minimal little-endian atom bytes. The native ABI presents a decimal
string and the observation pads the atom to 16 bytes. The rejection checks
cover an extra Compact read argument and a native mint amount of 2^128.

The same ZKIR 3.2.1 revision sized both relations. These are in-process
conformance and keyless synthesis measurements for this one read.
[Compact pin](https://github.com/LFDT-Minokawa/compact/releases/tag/compactc-v0.36.1) ·
[ZKIR source](https://github.com/midnightntwrk/midnight-zkir/tree/7a51b3385bbf4bce3604df87a7c70867c9ab43c0)

## Matched totalSupply reproduction

The commands in this section, in the sweep and transfer reproduction sections and in
"Reproduction and limits" belong to the older revision that was measured and do not
run on the current code.

Use the pinned OpenZeppelin checkout and Compact 0.36.1 reference from the
reproduction notes. Set `COMPACTC_0361` to the compiler executable,
`COMPACT_RUNTIME_0210` to the Compact Runtime 0.21.0 package directory,
`OZ_SOURCE` to the OpenZeppelin checkout at
`f85f1a23685c6bbedfc8c2589ae3aa128aff7c46`, and `ZKIR_321` to the
selected ZKIR 3.2.1 sizing executable.

```sh
set -eu
scratch=$(mktemp -d)
trap 'rm -rf -- "$scratch"' EXIT
LAKE_ARTIFACT_CACHE=true LAKE_RESTORE_ARTIFACTS=true lake build noctium
.lake/build/bin/noctium compile examples/openzeppelin/ConfidentialToken.lean \
  --target profiles/midnight-ledger-9-zkir-3.2.1-target.json \
  --emit ledger --emit witness \
  --ledger-read-bound OpenZeppelinPort.ConfidentialToken.totalSupply \
  --output "$scratch/native"

NOCTIUM_TOTAL_SUPPLY_ARTIFACTS="$scratch/native" \
NOCTIUM_TOTAL_SUPPLY_RESULT="$scratch/native.json" \
  cargo +1.100.0 test --manifest-path runtime/Cargo.toml --locked \
    --no-default-features --features zkir-321 --test confidential_token \
    confidential_token_total_supply_native_observation -- --exact --ignored
node tests/compact/confidential-token-total-supply.mjs \
  "$COMPACTC_0361" "$COMPACT_RUNTIME_0210" "$OZ_SOURCE" "$scratch/compact" \
  > "$scratch/compact.json"

# Compare the read ABI and observed cases before sizing.
python3 - "$scratch/native.json" "$scratch/compact.json" <<'PYTHON'
import json
from pathlib import Path
import sys
native, compact = [json.loads(Path(name).read_bytes()) for name in sys.argv[1:]]
assert (native["abi"], native["cases"]) == (compact["abi"], compact["cases"])
state = compact["compact"]["stateMapping"]
atoms = [state[key] for key in ["cellEncodingAtZero", "cellEncodingAtTen"]]
assert [atom["value"][0]["$bytes"] for atom in atoms] == native["native"]["ledgerValueAtomHex"]
PYTHON

"$ZKIR_321" mock-compile "$scratch/native/OpenZeppelinPort.ConfidentialToken.totalSupply.zkir"
"$ZKIR_321" mock-compile "$scratch/compact/zkir/totalSupply.zkir"
```

## Paired sweep state observations

Both generated interfaces accepted a no-argument sweep and returned the
same Bytes32 caller. The test registered two synthetic accounts and minted
pending credits of 12 and 7. Both sides checked the ElGamal ciphertext sum
and identity reset. The amounts below describe this seeded fixture.
[Observations and artifact hashes](oz-sweep-comparison.json)

| Observed amount | Before | After |
| --- | ---: | ---: |
| Alice spendable | 0 | 12 |
| Alice pending | 12 | 0 |
| Bob spendable | 0 | 0 |
| Bob pending | 7 | 7 |
| Total supply | 19 | 19 |

Bob's checked ciphertexts and memo history stayed unchanged. Both sides
rejected the same unregistered caller and preserved the input state. The
Noctium run also replaced Alice's pending candidate with the old identity
ciphertext and rejected it at the native check.

The actual state paths are Noctium's `balances[accountId]` and
`pending[accountId]` and Compact's `Token__balances[accountId]` and
`Token__pending[accountId]`. The Noctium host witness takes the account ID
and eight old ciphertext coordinates and binds them to ledger reads. The
Compact circuit derives the ID and reads both ledger paths directly. Both
ZKIR headers have two scalar outputs and no declared inputs. Their
instruction streams bind inputs differently. This evidence qualifies the
tested state transition and leaves paired K and rows unreported.
[Native port](../../examples/openzeppelin/ConfidentialToken.lean) ·
[Pinned token module](https://github.com/OpenZeppelin/compact-contracts/blob/f85f1a23685c6bbedfc8c2589ae3aa128aff7c46/contracts/src/token/ConfidentialFungibleToken.compact)

## Paired sweep reproduction

Use the same pinned Compact compiler, runtime and OpenZeppelin checkout as
the totalSupply comparison. The native replay uses the stock Noctium port
and the selected Ledger 9.1.0.1 / ZKIR 3.2.1 profile.

```sh
set -eu
scratch=$(mktemp -d)
trap 'rm -rf -- "$scratch"' EXIT
lake build Noctium.Compiler Noctium.Frontend Noctium.Cli
lake env lean --run NoctiumMain.lean compile examples/openzeppelin/ConfidentialToken.lean \
  --target profiles/midnight-ledger-9-zkir-3.2.1-target.json \
  --emit ledger --emit witness --dedup-range-checks --output "$scratch/native"
NOCTIUM_SWEEP_ARTIFACTS="$scratch/native" NOCTIUM_SWEEP_RESULT="$scratch/native.json" \
  cargo +1.100.0 test --manifest-path runtime/Cargo.toml --locked \
    --no-default-features --features zkir-321 --test confidential_token \
    confidential_token_sweep_native_observation -- --exact --ignored
node tests/compact/confidential-token-sweep.mjs \
  "$COMPACTC_0361" "$COMPACT_RUNTIME_0210" "$OZ_SOURCE" "$scratch/compact" \
  > "$scratch/compact.json"
python3 - "$scratch/native.json" "$scratch/compact.json" <<'PYTHON'
import json
from pathlib import Path
import sys
native, compact = [json.loads(Path(name).read_bytes()) for name in sys.argv[1:]]
for field in ["before", "after", "returnedCaller", "siblingUnchanged"]:
    assert native["observation"][field] == compact["observation"][field]
PYTHON
```

## Paired transfer state observations

The in-process replay starts after two synthetic registrations, pending
mints of 12 for Alice and 7 for Bob, and Alice's sweep. Alice transfers 5
to Bob. Both sides return Alice's Bytes32 account ID and settle the
recipient credit in pending state. Bob's memo count grows from one to two,
and the newest memo decrypts to 5. An independent attempt to send 13
from the original snapshot fails on both sides and preserves that snapshot.
[Observations and artifact hashes](oz-transfer-comparison.json)

| Observed amount | Before | After |
| --- | ---: | ---: |
| Alice spendable | 12 | 7 |
| Alice pending | 0 | 0 |
| Bob spendable | 0 | 0 |
| Bob pending | 7 | 12 |
| Total supply | 19 | 19 |

Compact takes a `Bytes<32>` recipient and a `Uint<128>` amount as
circuit arguments, with three scalar lanes in the ZKIR input header.
Noctium has an empty call-input header. Its witness control declares a
public recipient and a private 128-bit amount, along with public
candidates for the caller, recipient key, prior ciphertext coordinates
and credit epoch. The native plan binds the state candidates to ledger
reads. Compact reads the corresponding state in the circuit. The
return and tested logical changes match. The different input and state
bindings leave this case unqualified for paired K and row measurements.

## Paired transfer reproduction

Use the same Compact compiler, runtime and OpenZeppelin inputs as the sweep.

```sh
set -eu
mkdir -p build/experiments
scratch=$(mktemp -d "$PWD/build/experiments/token-transfer.XXXXXX")
trap 'rm -rf -- "$scratch"' EXIT
lake build Noctium.Compiler Noctium.Frontend Noctium.Cli
lake env lean --run NoctiumMain.lean compile examples/openzeppelin/ConfidentialToken.lean \
  --target profiles/midnight-ledger-9-zkir-3.2.1-target.json \
  --emit ledger --emit witness --dedup-range-checks --output "$scratch/native"
NOCTIUM_TRANSFER_ARTIFACTS="$scratch/native" NOCTIUM_TRANSFER_RESULT="$scratch/native.json" \
  cargo +1.100.0 test --manifest-path runtime/Cargo.toml --locked \
    --no-default-features --features zkir-321 --test confidential_token \
    confidential_token_transfer_native_observation -- --exact --ignored
node tests/compact/confidential-token-sweep.mjs \
  "$COMPACTC_0361" "$COMPACT_RUNTIME_0210" "$OZ_SOURCE" "$scratch/compact" transfer \
  > "$scratch/compact.json"
python3 - "$scratch/native.json" "$scratch/compact.json" <<'PYTHON'
import json
from pathlib import Path
import sys
native, compact = [json.loads(Path(name).read_bytes()) for name in sys.argv[1:]]
for field in ["before", "after", "returnedCaller"]:
    assert native["observation"][field] == compact["observation"][field], field
native_memo, compact_memo = [result["observation"]["memo"] for result in [native, compact]]
assert native_memo["bobCountBefore"] == compact_memo["bobMemoCountBefore"]
assert native_memo["bobCountAfter"] == compact_memo["bobMemoCountAfter"]
assert native_memo["transferredAmount"] == compact_memo["newestMemoDecryptsTo"]
for result in [native, compact]:
    assert result["rejection"]["rejected"] is True
    assert result["rejection"]["stateUnchanged"] is True
PYTHON
```

## Reproduction and limits

```sh
.lake/build/bin/noctium compile examples/openzeppelin/ConfidentialToken.lean \
  --target profiles/midnight-ledger-9-zkir-3.2.1-target.json \
  --emit ledger --emit witness --dedup-range-checks --output FRESH_DIRECTORY

compactc --skip-zk \
  contracts/test/integration/_mocks/ComposedConfidentialFungibleTokenPublicSupply.compact \
  FRESH_DIRECTORY

zkir mock-compile ENTRYPOINT.zkir
```

Use fresh output directories and serial timed runs. The Compact compiler ran externally from temporary storage and is not a Noctium build/runtime dependency. The [official release](https://github.com/midnightntwrk/compact/releases/tag/compactc-v0.36.1) archive SHA-256 was verified before execution. Machine-readable runs, hashes and counts are retained in [oz-compile-performance.json](oz-compile-performance.json).

The first historical Noctium timing sample overlapped one small sizing process; the subsequent two source runs and all Compact runs ran without concurrent benchmark synthesis. RSS was recorded for the last two Noctium runs and all Compact runs. Background system activity was not controlled. No key-generation/proving-time conclusion follows from these source timings or from matching K. Broad compiler optimization remains under [issue 74](https://github.com/awjreynolds/noctium/issues/74).

## Rewrites that reduce circuit size

The [readiness page](zkir-optimization-readiness.md#readiness-by-rewrite) lists the
theorem and premises of each rewrite.

### Exact range-check deduplication

The compiler keeps the first unconditional check for an SSA operand and removes later checks of an equal or greater width. Generate fresh proving and verifier keys for any changed relation.

Lean checks `RangeDedup.preserves_decoded` against the actual JSON pass and the independent scalar ZKIR decoder. For instruction lists accepted by that decoder, the optimized list also decodes, preserves ordered non-range instructions, and has the same satisfying assignments. The model covers the scalar decoder's instruction set. The ZKIR verifier, expanded instruction set and ledger execution require separate evidence. [Preservation theorem](../../Noctium/Verification/RangeDedup.lean)

### Fold literal Bytes32 hash-vector packing

A direct Bytes32 literal in a hash vector uses its canonical FAB fields as
immediates. The compiler retains symbolic packing and input constraints.
The independent producer checks the same ordered hash operands. The
[native test](../../runtime/tests/native_byte_packing.rs) compares the digest with a
reference and rejects a changed digest.

### Fold zeros

An addition with a literal zero reuses the other operand and keeps the range
constraint of a UInt sum. The packer emits a zero immediate for a chunk of zero
bytes, and combines consecutive low-order zero bytes into one multiplication.
[Addition checks](../../tests/ScalarCseParity.lean) ·
[Packing checks](../../tests/NativeBytePacking.lean)

### Reuse existing byte leaves

Static slices select byte leaves directly when the inputs already use that
representation. With `--dedup-range-checks`, the comparison pass also replaces a
repeated `less_than` with a copy. It uses the same ordered SSA operands and bit
width, and keeps the output names and all assertion sites.

The [local payment benchmark](../../scripts/proofs/replay-inspect-payment-cost.sh)
prints the K, rows, relation digest and verifier key digest of `inspectPayment`
with and without comparison reuse. It also times fresh proofs:

```sh
bash scripts/proofs/replay-inspect-payment-cost.sh
```

It runs one warm-up pair and 20 measured pairs in alternating order. Use `--smoke`
to check the procedure with one measured pair. The script removes temporary keys
and compiler output on exit. Redirect stdout to keep the JSON report.

The timer surrounds the native prove call. Each fresh worker's peak
resident memory includes input and key loading, proving, verification
and rejection checks. A separate process generates the keys before
timing. All proofs must verify with the same ordered statement. Both
modes must reject an altered private frame and a wrong public commitment.
One synthetic payment on one host does not predict speed or memory use for other
operations or end-to-end calls.

### Reuse checked Jubjub coordinates

The compiler reuses a reconstructed Jubjub point only after emitting both
coordinate roundtrip equalities. Further uses of the same ordered SSA operands
reuse the checked point. The native producer still requires both equalities.
