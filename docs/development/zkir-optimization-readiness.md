# ZKIR optimization readiness

> Current qualification needs evidence from R16-review. See the [pending records](../compatibility/pending-evidence.json) before using the historical results.

This record lists each circuit rewrite, when it runs and which theorem covers
it. It records no circuit sizes or key digests. The replays below print them for
the `midnight-ledger-10-zkir-4.0.0-rc.2` target. A rewrite without a covering
theorem is marked not ready, even where ordinary builds already use it.

## Readiness by rewrite

Ordinary builds run the range and assertion passes.
`--dedup-range-checks` adds comparison reuse. Its name predates the current
default. `--ledger-read-bound` turns all three passes off for every
entrypoint in the build.
[Mode selection](../../Noctium/Compiler.lean) · [Pass order](../../Noctium/Backend/Zkir.lean)

The remaining rewrites happen during lowering. They have no switch, so the
compiler cannot emit a current baseline without them.

| Rewrite | Runs | Covering theorem | Premises | Ready |
| --- | --- | --- | --- | --- |
| Drop a range check already covered by an equal or narrower one | Default | `RangeDedupKernel.parsed_range_run_preserves_kernel` | Both arrays decode as scalar instructions | Yes, scalar operations |
| Same, for operations with curve and byte rows | Default | `lowerings_preserve` in [processor checks](../../proofs/ConfidentialTokenMintProcessorChecks.lean) | Accepted lowerings. Range, assertion and comparison rows pass the executable row checks | Yes, for modeled execution |
| Drop a repeated assertion on the same wire | Default | `RangeDedup.removeDuplicateAssertions_preserves_decoded`, `lowerings_preserve` | As for the two range rows above | Yes, same scopes |
| Replace a repeated comparison with a copy | Opt-in | `lowerEntrypoint_comparison_preserves_scalarCall_bytes`, `lowerings_preserve` | Accepted lowerings, scalar opcode profile, no foreign inputs, strict byte decoding | Yes, stays opt-in |
| Drop range checks on certified ledger reads | Opt-in, one entrypoint | `emitted_equivalent` in [UInt128ReadBound](../../Noctium/Verification/UInt128ReadBound.lean) and [LedgerByteReadBounds](../../Noctium/Verification/LedgerByteReadBounds.lean) | The ledger authenticated a read atom of the certified width | Narrow. Source marks the path experimental |
| Fold a literal zero in Native or UInt addition, and a select with equal arms | Always | `ScalarNormalization.normalize_sound`, `ScalarExpressionLowering.lowerExpr_complete` | Scalar expression admission | Yes, scalar operations |
| Common subexpressions: add, multiply, equality, negation, not, select, transient hash | Always | `ScalarLowering.cached_add_meaning`, `cached_mul_meaning` and five `ScalarCache.cached_*_meaning` theorems. `lowerEntrypoint_scalarCall_sourceRequirements` covers accepted output | Cache trace invariant. Accepted lowering with the scalar opcode profile | Yes, scalar operations |
| Common subexpressions: every cached key, including curve, byte, foreign-field and hash keys | Always | `circuit_reuse_shipped` and `entrypoint_reuse_shipped` in [ReuseShipped](../../Noctium/Verification/ReuseShipped.lean), over `circuit_reuse_exact` and `entrypoint_reuse_exact` in [ReuseCompiled](../../Noctium/Verification/ReuseCompiled.lean). `fingerprint_layout` in [ReuseFingerprint](../../Noctium/Verification/ReuseFingerprint.lean) | Accepted ordinary build. A value that passes a range check passes every wider one | Yes, for each reuse in the shipped program |
| Same, with opened points and repeated gates, all undone at once | Always | `circuit_unshared` in [ReuseApartCircuit](../../Noctium/Verification/ReuseApartCircuit.lean) and `entrypoint_unshared` in [ReuseApartLedger](../../Noctium/Verification/ReuseApartLedger.lean) | Accepted ordinary build. The evaluator meets `Lawful` and `RangeRule`. A ledger call also needs `wellScoped`, which is checked by running it | Yes, for the whole shipped program |
| Byte packing: zero chunks, zero runs, zero suffixes, literal Bytes32 fields | Always | `packing_shipped` and `field_site` in [ReuseSites](../../Noctium/Verification/ReuseSites.lean), over `packBytes_exact` in [ReusePacking](../../Noctium/Verification/ReusePacking.lean) | Accepted ordinary build. The evaluator meets `Rules`. The packed bytes are leaves of one source byte string | Yes, for each use of leaves at a site |
| Byte leaf and slice reuse | Always | `byteAt_shipped`, `byteAt_site`, `slice_shipped`, `concat_shipped`, `reversedByte_shipped` and `widened_shipped` in [ReuseSites](../../Noctium/Verification/ReuseSites.lean), over [ReuseLeaves](../../Noctium/Verification/ReuseLeaves.lean) | As for packing. `concat_shipped` needs both sides to be leaves | Yes, for each use of leaves at a site |
| Join after a prefix of whole chunks, with a packed side | Always | `join_visited` in [ReuseJoins](../../Noctium/Verification/ReuseJoins.lean), over [ReuseChunks](../../Noctium/Verification/ReuseChunks.lean) | As for packing. `Lengths`: each digest row returns its fixed length and each `to_bytes` row returns 32 bytes. The pinned executor meets that only when it is [restricted to refuse two kinds of point](#what-the-reuse-theorems-say). `NoForeignBytes`: the program converts no foreign value to bytes | Yes, for programs with no foreign conversion and under that restriction |
| Jubjub coordinate reuse | Always | `circuit_open_shipped`, `entrypoint_open_shipped` and `reconstruction_shipped` in [ReuseShipped](../../Noctium/Verification/ReuseShipped.lean), over [ReuseCoordinates](../../Noctium/Verification/ReuseCoordinates.lean) | As for common subexpressions. Reconstruction also needs an accepted `constrain_eq` row to read equal values. Nothing is assumed about `from_coordinates` | Yes, for each reuse in the shipped program |
| Prune constant-true conditions | Always | `Passes.pruneEntrypoint_run`, `pruneEntrypoint_disclosure` | None beyond the source semantics | Yes, at source level |

Lean reports only `propext`, `Classical.choice` and `Quot.sound` for the
theorems named in the table.

`lowerings_preserve` takes the row decoder as a parameter. Its checks cover
only range, assertion and comparison rows. The token replay supplies the
scalar decoder, which rejects curve and byte rows in both modes, so it checks
the premises and does not execute a whole token operation.

### What the reuse theorems say

The `Reuse` theorems are about the compiler's own lowering functions and hold in
both directions. The `_shipped` theorems describe the rows an ordinary build
emits, after the range and assertion passes.

- **Hits.** Every cache lookup that succeeds during the lowering does so at an
  earlier state of that same lowering, and undoing the reuse there leaves the
  behaviour of the shipped rows unchanged. The result is compared with the rows
  as they are, and again after the default passes. The theorems name the lookups
  through a `Code` that the proof builds from the compiler's helpers. Exactness
  itself holds for every cache entry at every earlier state, so it does not depend
  on that list.
  [ReuseHits](../../tests/ReuseHits.lean) takes one real hit with two later rows
- **Leaves.** `narrow_bytes` and `narrow_unsigned` in
  [ReuseNarrow](../../Noctium/Verification/ReuseNarrow.lean) show that every byte
  leaf of a validated expression is below 256 in every accepted assignment, so no
  theorem assumes it. The bound comes from input range rows, literal checks and
  the check on each bounded integer
- **All at once.** `circuit_unshared` and `entrypoint_unshared` compare the shipped
  rows with [ReuseFree](../../Noctium/Verification/ReuseFree.lean), a copy of the
  lowering that never looks up a cached row, an opened point or an earlier gate. Each
  program accepts the source inputs the other accepts and shows the same input
  stream, transcript and returned values. The copy still folds zeros and passes byte
  leaves through, so those two rewrites are covered at each site and not by this
  theorem
- **Chunks.** For an evaluator that meets `Rules` and `Lengths`, and a program that
  meets `NoForeignBytes`, `operand_visited` shows that a byte operand holds one byte
  string of its type's length, in leaves or in packed chunks. `Lengths` says that
  every `to_bytes` row returns 32 bytes. The pinned executor returns 33 for a
  secp256k1 or secp256r1 point, so the bound applies to that executor restricted to
  refuse those two points at `to_bytes`. No covered circuit was found where the
  restriction matters. The compiler accepts only Native, Jubjub scalar and Jubjub
  point values for the conversions that `NoForeignBytes` leaves in. That the executor
  then sees only those types rests on type inference and is not proved. The bound comes from input range
  rows, ledger read requirements, literal checks and the length of the row that
  packed it. This covers inputs, ledger values, hash results, slices, joins and
  selects
- **Sites.** `circuit_visits` covers every condition and returned field of an
  accepted circuit. `entrypoint_visits_inside` covers every condition, output, ledger
  read, read guard, ledger operation and returned field of an accepted ledger call
  that is `wellScoped`. Both include each expression inside those, at any depth. The
  `_visited` theorems in [ReuseDepth](../../Noctium/Verification/ReuseDepth.lean)
  apply the byte theorems there. [ReuseSites](../../tests/ReuseSites.lean) and
  [ReuseJoins](../../tests/ReuseJoins.lean) use them on compiled programs
- **Evaluator.** `nativeRows` in
  [ReuseEvaluator](../../Noctium/Verification/ReuseEvaluator.lean) is executable
  and meets every rule the theorems use (`nativeRows_rules`). It gives no result for
  curve and hash rows, so it accepts no assignment for a program that has one. For
  `burn` and `transfer` both directions then hold with nothing to compare. No
  executable evaluator exercises coordinate reuse on an accepting run. The theorems
  still hold for any evaluator that meets the rules
- **Interchange.** The byte theorems state their result as `Interchange` in
  [ReuseSplice](../../Noctium/Verification/ReuseSplice.lean). It adds the rows of
  the step without reuse and lets later rows read their result. The rows of the
  original step stay beside them, because later rows may share those rows. Nothing
  is removed

They leave these things open:

- the pinned executor and its circuits. That they meet `Rules`, `Lawful` and
  `RangeRule` is a trusted premise. No theorem here shows it. `Lawful` includes the
  assumption that an accepted `less_than` row gives zero or one. They do not meet
  `Lengths` as it stands. The trusted premise there is for the executor restricted
  as described under Chunks
- byte strings converted from a foreign value, including the round trip inside a
  foreign decode. The `to_bytes` row does not record the type it converts, so nothing
  in the program fixes the length. `NoForeignBytes` leaves out any program that has
  such a conversion
- a theorem that every accepted ledger call is `wellScoped`. The compiler checks plan
  expressions in the full environment and not where each is lowered.
  [ReuseFree](../../tests/ReuseFree.lean) and [ReuseJoins](../../tests/ReuseJoins.lean)
  run the check on six calls of this repository, and each one passes
- one theorem that also undoes zero packing and byte leaves across a whole program

[A script](../../scripts/proofs/check-reuse-theorems.sh) builds these theorems and
runs their tests:

```sh
bash scripts/proofs/check-reuse-theorems.sh
```

### Test evidence for the evaluator

[A replay](../../scripts/proofs/replay-reuse-evaluator.sh) runs generated
programs in `nativeRows` and in the pinned ZKIR executor. The programs use
all 29 field, byte, Boolean, checking and input operations that it models, except
`output`, near range and type boundaries. Each program exposes every value
through Impact once it exists, and a build-time check confirms this for programs
that finish. Both must accept the same programs with equal values, and stop the
others at the same row. The executor must reject each copy with one exposed value
changed. The default is 2,000 programs.

This is a test and not a proof. It covers the executor and not its circuits.
Curve and hash rows, foreign fields and `add`, `mul` and `neg` on Jubjub scalars
are outside `nativeRows`. No reuse theorem assumes anything about them.

```sh
bash scripts/proofs/replay-reuse-evaluator.sh
```

The value checks in [NativeBytePacking](../../tests/NativeBytePacking.lean)
are fixed examples. The producer independently derives the same packed term
and rejects a mismatch, which is translation checking without a value theorem.
[#97](https://github.com/awjreynolds/noctium/issues/97) lists common
subexpressions and byte packing among its certification deliverables.

## Token relations before and after the default passes

The baseline calls the production lowerer with its passes disabled. The
[emitter](../../scripts/proofs/TokenUnoptimized.lean) is needed because the
CLI has no such mode. The replay requires that each changed relation only
loses range checks that an earlier check on the same wire already covers. It
refuses any other changed, added or reordered instruction.

It also requires the default and `--dedup-range-checks` builds to be byte-identical.
Comparison reuse then changes no token relation and needs no new token artifacts
or keys. `burn` and `transfer` must change, and each relation that changes must
have a new verifier key. Rows and K do not measure proving time. The replay does
not generate token proofs or deploy these keys.

### Accepted and rejected calls

The native checker accepts the same transfer, and the same burns of 0, 2 and
12, against both relations. It rejects a stale burn after a positive debit and
a changed private balance. A transfer above the balance fails during witness
execution, before either relation runs.

The [focused burn case](../../scripts/proofs/native/burn_rewrite.rs) changes
the private amount after a valid burn of 2 from 12. Both relations reject each
change with the same range error. An amount of 13 makes the remainder
negative and fails the 248-bit check. An amount of 2^128 fails the 128-bit
check. Removing the kept checks as well makes both range errors disappear, so
the errors come from the checks the pass must keep. Later assertions still
reject those two values.

The [transfer case](../../scripts/proofs/native/transfer_rewrite.rs) does the same
after a valid transfer of 5 from 12, past the witness step. Amounts of 13 and 2^128
fail the same two checks in both relations, and both errors disappear without the
kept checks. An amount of 6 is in range. Both relations refuse it at the first
ledger write that carries a coordinate of the changed ciphertext.

### Reproduce

The replay needs the [published `zkir-v4` program](sdk-rewrite-measurements.md).
`--keys` also needs the K14 and
K16 parameters. It prints JSON and removes its temporary files.

```sh
source scripts/noctium-dev-env.sh
python3 scripts/proofs/replay-token-rewrite-cost.py \
  "$NOCTIUM_CHECKOUT/build/published/zkir-v4" \
  --keys "$NOCTIUM_CHECKOUT/build/verified-params"
```

With `--native-only` in place of the program, the replay does not need it. It checks no sizes or keys. The
[Foundation workflow](../../.github/workflows/foundation-source-evidence.yml) runs it that way.

## Private claim and guarded witness

Each replay requires byte-identical relations from the default and
`--dedup-range-checks` builds, so neither operation needs a new verifier key. The
private claim replay must reject a second claim. The guarded witness replay must
reject a changed inactive transcript.

```sh
bash scripts/proofs/replay-private-claim-comparison.sh
bash scripts/proofs/replay-guarded-witness-comparison.sh
```

## Relations changed by comparison reuse

`BoundedScalars.apply` changes. The
[policy record](bounded-scalars-policy.md#certified-comparison-reuse) describes its
certificate, replay and rejected cases.

The payment comparison uses a canonical frame. Noctium refuses a frame with nonzero padding. Compact accepts it. Historical costs describe the recorded circuit.

`inspectPayment` changes too. The [replay](../../scripts/proofs/replay-rewrite-identities.py)
requires every repeated comparison to become a copy of the first result and every
other instruction to stay the same. Both builds must share one Impact plan.

Both relations must accept a payment of 300, the largest allowed amount, and
reject the same call with the private amount changed to 301, at the assertion
on the kept comparison. With the comparisons replaced by true, that assertion
passes and only the return commitment rejects the call.

## Byte packing at the current revision

`packBytes` in the [lowerer](../../Noctium/Backend/Zkir.lean) folds zeros on
every call and takes no mode. The
[producer check](../../Noctium/Backend/NativeMeaning.lean) derives the same folded
term, so it refuses a lowerer without the fold. The baseline is under
[always-on rewrites](#always-on-rewrites-before-and-after).

The `HashVectorFold.measureHashVector` relation hashes one literal and one private
Bytes32 value. The native checker must accept the call. After one bit of the folded
literal changes in the relation, it must reject the same call.

The [replay](../../scripts/proofs/replay-rewrite-identities.py) covers this
section and `inspectPayment`. It needs the [published `zkir-v4` program](sdk-rewrite-measurements.md)
and a directory with the K9, K10 and K13 parameters. It generates keys and no proofs.

```sh
source scripts/noctium-dev-env.sh
python3 scripts/proofs/replay-rewrite-identities.py \
  "$NOCTIUM_CHECKOUT/build/published/zkir-v4" PARAMETER_DIRECTORY
```

## Always-on rewrites before and after

The shipped compiler cannot emit a baseline without the rewrites that every
lowering runs. The [replay](../../scripts/proofs/replay-always-on-rewrites.py)
copies the lowerer into a temporary module, removes its theorems and adds one
switch for each rewrite. The edits are listed in the script, and it stops when
the lowerer no longer matches them. With every switch on, the copy must emit the
shipped bytes of every operation it is run on. The default range and assertion
passes run in every build, so the difference comes from the switch.

A baseline is a measurement. It is not an earlier compiler release, and no build
emits it. The replay turns each switch off alone and then all of them. The baseline
without any of the four also repeats every row that sharing would remove, so it
exceeds the separate costs.

The Ledger 10 replay reproduced 23 shipped outputs byte for byte.
The published ZKIR 4.0.0-rc.2 compiler measured these sizes with all four
rewrites disabled and with the shipped settings.

| Operation | Baseline instructions | Baseline rows | Baseline K | Shipped instructions | Shipped rows | Shipped K |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| `inspectPayment` | 9,640 | 9,656 | 14 | 215 | 657 | 10 |
| `measureHashVector` | 193 | 7,719 | 13 | 127 | 3,913 | 13 |
| `burn` | 2,884 | 142,928 | 18 | 516 | 14,738 | 14 |
| `transfer` | 9,169 | 743,773 | 20 | 688 | 38,474 | 16 |

The run derived verifier keys for all four shipped relations. The baseline
burn and transfer relations exceeded the available parameter sizes.

For `inspectPayment`, `measureHashVector`, `burn` and `transfer` the replay prints
instructions, rows, K, the relation digest and whether the producer check accepts.
The producer check derives the shipped terms from the source, so it can refuse a
baseline whose terms differ. A baseline whose K has no pinned parameters gets no
verifier key. A changed relation of the same size may keep its key, because opening
the same point again adds an instruction and no constraint. A relation that changes
size must have another key.

The native checker must give the shipped relation and the baseline without any of the
four the same verdicts on each call below:

| Operation | Accepted by both | Rejected by both |
| --- | --- | --- |
| `transfer` | A transfer of 5 from 12 | An amount of 6, at the published coordinates of the new ciphertext. An amount of 13, at the 248-bit check. An amount of 2^128, at the 128-bit check |
| `burn` | Burns of 0, 2 and 12, and a burn of 2 from 12 | An amount of 13, at the 248-bit check. An amount of 2^128, at the 128-bit check |
| `inspectPayment` | A payment of 300 | A payment of 301, at the comparison |
| `measureHashVector` | One private payload | The payload with one limb changed, at the call commitment |

This replay derives keys and generates no proof. It needs the
[published `zkir-v4` program](sdk-rewrite-measurements.md)
and a directory with the K9, K10, K13, K14 and K16 parameters.

```sh
source scripts/noctium-dev-env.sh
python3 scripts/proofs/replay-always-on-rewrites.py \
  "$NOCTIUM_CHECKOUT/build/published/zkir-v4" --keys PARAMETER_DIRECTORY
```

## What this record leaves open

- The open points under [the reuse theorems](#what-the-reuse-theorems-say).
- Verifier keys for baselines at a K outside those pinned parameters.
- The baselines without always-on rewrites come from a copy of the lowerer. The
  replay generates no proof from any of them.
