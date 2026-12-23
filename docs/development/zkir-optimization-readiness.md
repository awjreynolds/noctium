# ZKIR optimization readiness

This record lists each circuit rewrite, when it runs and which theorem covers
it. Measurements are from `28361bcc` with the pinned ZKIR 3.2.1 profile, on
the source and compiler files of that revision. A rewrite without a covering
theorem is marked not ready, even where ordinary builds already use it.

## Readiness by rewrite

On the 3.2.1 profile, ordinary builds run the range and assertion passes.
`--dedup-range-checks` adds comparison reuse. Its name predates the current
default. `--ledger-read-bound` turns all three passes off for every
entrypoint in the build. Other profiles run comparison reuse and the two
default passes only when `--dedup-range-checks` is set.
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
| Common subexpressions: every cached key, including curve, byte, foreign-field and hash keys | Always | `circuit_reuse_exact` and `entrypoint_reuse_exact` in [ReuseCompiled](../../Noctium/Verification/ReuseCompiled.lean), `fingerprint_layout` in [ReuseFingerprint](../../Noctium/Verification/ReuseFingerprint.lean) | Accepted lowering with the default passes off. Each reuse is undone on its own. Any evaluator that is a function of a row's constants and operands. The state at the reuse is an `Earlier` state of the lowering, which is proved only for the final state | Conditional on the `Earlier` premise |
| Byte packing: zero chunks, zero runs, zero suffixes, literal Bytes32 fields | Always | `packBytes_exact` in [ReusePacking](../../Noctium/Verification/ReusePacking.lean) | Native add and multiply act as field operations. At most 31 bytes, each below 256, with names that already exist | Per lowering step only |
| Byte leaf and slice reuse | Always | `slice_reuse_exact`, `concat_reuse_exact`, `byteAt_reuse_exact`, `reversedByte_reuse_exact` and `widenedByte_reuse_exact` in [ReuseLeaves](../../Noctium/Verification/ReuseLeaves.lean) | The native byte rows have the values stated in `ByteRows`. Leaves are below 256 and ranges are in bounds | Per lowering step only |
| Jubjub coordinate reuse | Always | `circuit_open_exact`, `entrypoint_open_exact` and `reconstruction_exact` in [ReuseCoordinates](../../Noctium/Verification/ReuseCoordinates.lean) | As for common subexpressions. Reconstruction also needs an accepted `constrain_eq` row to read equal values. Nothing is assumed about `from_coordinates` | Conditional on the `Earlier` premise |
| Prune constant-true conditions | Always | `Passes.pruneEntrypoint_run`, `pruneEntrypoint_disclosure` | None beyond the source semantics | Yes, at source level |

Lean reports only `propext`, `Classical.choice` and `Quot.sound` for the
theorems named in the table.

`lowerings_preserve` takes the row decoder as a parameter. Its checks cover
only range, assertion and comparison rows. The token replay supplies the
scalar decoder, which rejects curve and byte rows in both modes, so it checks
the premises and does not execute a whole token operation.

The `Reuse` theorems are about the compiler's own lowering functions and hold in
both directions. They leave six things open:

- that the lowering state at each actual reuse is `Earlier` than the final state.
  Only the final state itself is proved to be, and no rows follow that one
- that every byte leaf in a whole program is below 256. The compiler relies on
  input range rows, literal checks and `isWidenedByte`
- a whole-program theorem for packing and byte leaves
- that the Rust executor and circuits satisfy the evaluator premises
- composition with the default range and assertion passes
- one theorem that undoes every reuse at once

The value checks in [NativeBytePacking](../../tests/NativeBytePacking.lean)
are fixed examples. The producer independently derives the same packed term
and rejects a mismatch, which is translation checking without a value theorem.
[#97](https://github.com/awjreynolds/noctium/issues/97) lists common
subexpressions and byte packing among its certification deliverables.

## Token relations before and after the default passes

The baseline calls the production lowerer with its passes disabled. The
[emitter](../../scripts/proofs/TokenUnoptimized.lean) is needed because the
CLI has no such mode on 3.2.1. The default passes change six of sixteen
relations. Each change only removes range checks that an earlier check on the
same wire already covers. No assertion, input, Impact group or output changes.

| Entrypoint | Instructions | Rows | K, both | ZKIR bytes |
| --- | ---: | ---: | ---: | ---: |
| `_move` | 726 → 683 | 41,588 → 38,922 | 16 | 68,996 → 66,391 |
| `approve` | 768 → 717 | 41,323 → 38,161 | 16 | 73,661 → 70,572 |
| `burn` | 537 → 516 | 16,233 → 14,931 | 14 | 48,012 → 46,738 |
| `burnFrom` | 696 → 669 | 38,891 → 38,027 | 16 | 69,682 → 67,989 |
| `transfer` | 731 → 688 | 41,596 → 38,930 | 16 | 69,487 → 66,882 |
| `transferFrom` | 986 → 945 | 62,804 → 61,492 | 16 | 99,680 → 97,112 |

The other ten relations are byte-identical in both modes. Rows and K do not
measure proving time, which this comparison did not time.

The default and `--dedup-range-checks` builds are also byte-identical across
all 53 files. Comparison reuse changes no token relation, so it needs no new
token artifacts or keys.

| Entrypoint | Passes | Relation SHA-256 | Verifier key SHA-256 |
| --- | --- | --- | --- |
| `_move` | Off | `8a6fda30d7a06098b9f325527f06c667f32b7731b29b377030cdacf3212a1a63` | `9c9a4933753fef023e0409523837b481e44ed0e7f8ed6ea546535561e749e6fe` |
| `_move` | Default | `220209a4f51206aaae63718b7129cda6c5606555dc7e9dec366d91082ecbdd62` | `7f545cc0fd2223c4ee5cbc48c2de1212de5a4973bb1a877aeec1b2d5e45df77e` |
| `approve` | Off | `3d55440bfae2e13e695b8344a93a3ed4ede7d94ecf4f5b350a8cbe9f55749837` | `743aeea1cb8aa7d2739576a5031bf86b2f03c1a556393d54ca153ba04a22e8dd` |
| `approve` | Default | `a57b9fcc8d832f42b6f8e4c5b59afb682739c76802660bea3a903be4bc06a882` | `92b628551003107c82d7452934e409a5ae7abcc3cb1c6de955a61de1e7566780` |
| `burn` | Off | `da65c5202b4bb7ff118aa83dd8e8c57089d1c42d272fd935260db87ad68129d5` | `5aeda8d828fa79ce3a1245cf46a237e402c49fb86932bcdc06334860f5276ee3` |
| `burn` | Default | `a4027a3f6813a48642557ae19a961a707d699a46478cffc26fc4ed83756cb796` | `c672268ea09a1a83e312c53ce5a2bf0111403a8b99274d4ffe266743a42c371d` |
| `burnFrom` | Off | `e14c612e552108fb90d699ddc2d149accb9d389f88f7e0a8a703dd957fd6e5d8` | `901512124f7e3a631a16c04be11d9eacc562add0146e2d2d4d5c4fe69a7ef4c9` |
| `burnFrom` | Default | `188727d570d632c2f34cc9f1f6a606fbb2df6be66762745f6b8c9c6012496ad5` | `0ab41edc76ff7e2165e3cbae5f32c3593d846caf291b791086442a6b38cd2623` |
| `transfer` | Off | `0386fabe6d28aa4776d9323ea26bb07a2545afbeae8ff21e426af5b0209e61d6` | `85d30c8a12a14c14c5dfff116d017633f3a99a13e5f468d18f2594b71cd14882` |
| `transfer` | Default | `c537781229acb5a258fba67c4a9b8e23c8e1408539b4518a672e485b2123b1ac` | `f41582bfe90e63e4e1ba2a5683107ec6a84a915d59991e2b23b6ca40861299e2` |
| `transferFrom` | Off | `7e9a5ce72ca161d8b3a3eec32cb480df8f3fb753e2feac9b7c4323b253026405` | `a18ec5877ae6030f257d7d81ab989d51058869c39664a8e1b0752371aff05cac` |
| `transferFrom` | Default | `0a7e86d93d69e071f4a8119ffdd813d868d45e6321d6290b9f29699e38c9fcdb` | `f2d9fba84f98b9b8c37413bb805338cfbfa4db9a29cd08fefb959285d4a8a2d5` |

Three key generation runs gave the same verifier digests. The replay does not
generate token proofs or deploy these keys.

### Accepted and rejected calls

The native checker accepts the same transfer, and the same burns of 0, 2 and
12, against both relations. It rejects a stale burn after a positive debit and
a changed private balance. A transfer above the balance fails earlier, during
witness execution.

The [focused burn case](../../scripts/proofs/native/burn_rewrite.rs) changes
the private amount after a valid burn of 2 from 12. Both relations reject each
change with the same range error. An amount of 13 makes the remainder
negative and fails the 248-bit check. An amount of 2^128 fails the 128-bit
check. Removing the kept checks as well makes both range errors disappear, so
the errors come from the checks the pass must keep. Later assertions still
reject those two values.

### Reproduce

The replay needs the local pinned ZKIR build. `--keys` also needs the K14 and
K16 parameters. It prints JSON and removes its temporary files.

```sh
source scripts/noctium-dev-env.sh
python3 scripts/proofs/replay-token-rewrite-cost.py \
  "$NOCTIUM_CHECKOUT/build/experiments/1608-zkir" \
  --keys "$NOCTIUM_CHECKOUT/build/verified-params/ledger-9-zkir-321"
```

## Private claim and guarded witness

Both replays passed on `28361bcc`. The default and `--dedup-range-checks`
builds are byte-identical, so neither relation changed and neither needs a
new verifier key.

| Operation | Rows | K | Relation SHA-256 | Rejected case |
| --- | ---: | ---: | --- | --- |
| `PrivateClaim.claim` | 297 | 9 | `8053020c4aad988696b0e22938d14747404646b772e08421d61aa71da779717e` | A second claim |
| `GuardedWitness.claim` | 92 | 7 | `ae9c1dfd4c301dec377089e4512645313677e304f72efc2b8f2821cd8fe36001` | A changed inactive transcript |

```sh
bash scripts/proofs/replay-private-claim-comparison.sh
bash scripts/proofs/replay-guarded-witness-comparison.sh
```

## Relations changed by comparison reuse

`BoundedScalars.apply` goes from 119 to 107 rows at K7. The
[policy record](bounded-scalars-policy.md#certified-comparison-reuse) holds
its certificate, relation digests, verifier keys and rejected cases, replayed
on `28361bcc`.

`inspectPayment` keeps two of its 65 comparisons and replaces 63 with copies.
Nothing else in the relation changes, and both builds share one Impact plan.

| `inspectPayment` | Instructions | Rows | K | Relation SHA-256 | Verifier key SHA-256 |
| --- | ---: | ---: | ---: | --- | --- |
| Default | 215 | 708 | 10 | `a70f2f66bfb89f48e76ed482170b1a6e6db273ff322c534271d718d9482dc2a2` | `88d7f6d1640e0c964fe75c0c7b20b911f7638eb9dec42c446e810dded9128c3c` |
| `--dedup-range-checks` | 215 | 330 | 9 | `9f7494528fcb49e07b74a116a3300b1ccfd8fa0fec91f04e05b134a96c2602fa` | `5db6d2678008a1dc76b5c86b08780def3ed200a98d1c9c723e49a1c2c8fce454` |

Both relations accept a payment of 300, the largest allowed amount. Both
reject the same call with the private amount changed to 301, at the assertion
on the kept comparison. With the comparisons replaced by true, that assertion
passes and only the return commitment rejects the call.

## Byte packing at the current revision

No current baseline exists for byte packing. `packBytes` in the
[lowerer](../../Noctium/Backend/Zkir.lean) folds zeros on every call and takes
no mode, and `Rewrites` selects only the range, assertion and comparison
passes. The [producer check](../../Noctium/Backend/NativeMeaning.lean) derives
the same folded term, so a lowerer without the fold would be rejected. The
[packing measurements](oz-compile-performance.md#fold-literal-bytes32-hash-vector-packing)
compared separate compiler revisions and give sizes without verifier keys.

The current `HashVectorFold.measureHashVector` relation hashes one literal and
one private Bytes32 value:

| Instructions | Rows | K | Relation SHA-256 | Verifier key SHA-256 |
| ---: | ---: | ---: | --- | --- |
| 127 | 3,949 | 13 | `f075908b6f04dc44bcda7bb75fdf0f0a696fc2a4c56376fcb93564579418eb7d` | `b43f59d15bf005dce733e504108b06c78085892cc4bab3ab060dbfa0b9e62adc` |

The native checker accepts the call. After one bit of the folded literal
changes in the relation, it rejects the same call.

The [replay](../../scripts/proofs/replay-rewrite-identities.py) covers this
section and `inspectPayment`. It needs the pinned ZKIR build and a directory
with the K9, K10 and K13 parameters. It generates keys and no proofs.

```sh
source scripts/noctium-dev-env.sh
python3 scripts/proofs/replay-rewrite-identities.py \
  "$NOCTIUM_CHECKOUT/build/experiments/1608-zkir" PARAMETER_DIRECTORY
```

## What this record leaves open

- Byte packing and byte leaf reuse need a whole-program theorem or an operation
  certificate before a proof claim about an operation can rely on them.
- The four rewrites that the `Reuse` theorems cover have no matched baseline at
  this revision. Their before-and-after sizes come from
  [older revisions](oz-compile-performance.md) and lack verifier identities. Byte packing now has its current identity.
