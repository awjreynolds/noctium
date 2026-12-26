# Operation sequences

Three fixed call sequences compare an operation's expected behaviour with two
runs of it: the Lean source entrypoint and the emitted ZKIR and Impact files in
the pinned Rust checker.

| Name | Operation | Calls |
| --- | --- | --- |
| `claim` | `PrivateClaim.claim` | Another member's nullifier, a claim, another campaign, a second member's claim, a retry |
| `mint` | `ConfidentialToken.mint` | Three credits to one account, a repeated epoch and a supply overflow |
| `escrow` | `EscrowVault.release` with `EligibilityRegistry.authorize` | Three refused pairs, the payout, a retry |

```sh
python3 -B tests/test_operation_sequences.py
python3 -B tests/operation-sequences/sequences.py
```

The first command takes under a second and needs neither Lean nor Rust. The
second compiles both sides from this checkout. With cached dependencies it took
about 8 minutes on a busy 16-core Mac. Add a name, such as `mint`, to run
one sequence.

## Files

- `sequences.json` holds the initial states, public synthetic inputs, hash
  results and expected observations. It also lists every entrypoint of each
  contract as covered or not covered. Its status is unapproved candidate.
- `sequences.py` holds a second statement of each policy, written from the
  [policy records](../operation-policy/README.md) without reading the contracts.
  The two must agree. The reduction needs it to predict shorter sequences.
- `Sequences.lean` and [`sequences.rs`](../../scripts/proofs/native/sequences.rs)
  run the two sides. On each accepted claim,
  [`row_checks.rs`](../../scripts/proofs/native/row_checks.rs) also inserts rows that the pinned
  VM must refuse, such as a comparison of an operand wider than its bit count.
- `reduced-failures.json` holds one reduced failure for each operation.
- `impact-traces.json` holds the ledger instructions of one accepted and one
  refused call of each operation and of each token entrypoint.
- [`token_traces.rs`](../../scripts/proofs/native/token_traces.rs) makes 33 fixed
  calls over the other 15 token entrypoints. They have no policy, so the run
  compares only their instructions and refusals. The name of this run is `token`.
  Four reads have no refused call, because their source has no condition.

Changing `sequences.json` changes the policy side. Review it, then update
`SEQUENCES_SHA256`. Use `--write` to replace the retained failures and traces.

## Result classes

| Class | Meaning |
| --- | --- |
| `match` | Reviewed source, and both runs gave the pinned observations |
| `policy-change` | The expected observations differ from the pinned ones |
| `implementation-change` | A run differs from the pinned observations. Can appear together with `policy-change` |
| `equivalent-variant` | The source changed and these sequences show no difference |
| `infrastructure-error` | A tool, fixture or output failed. Nothing was compared, and the exit code is 2 |

Each run checks the reviewed source and one example of every class. An
`impossible` edit adds a guard which no call can pass. It must fail progress on
both sides, because every statement about accepted calls would still hold.
[`PrivateClaimAdequacy.lean`](../../proofs/PrivateClaimAdequacy.lean) proves the
same for the claim's Lean policy.

## Reduced failures

| Operation | Edit | Calls left | First difference |
| --- | --- | --- | --- |
| Claim | Remove the unused-nullifier check | 2 of 5 | The retry is accepted |
| Mint | Write the minted value as the new supply | 2 of 5 | Supply is 7 instead of 17 |
| Escrow | Remove the three single-use checks | 2 of 5 | The retry is accepted and the credit falls from 42 to 0 |

Each record names the edit, the reviewed and edited digests, the initial state
and the policy, source and native rows. Private inputs read `<private>`. Use
`fixtureStep` to find them in `sequences.json`. Removing either remaining call
removes the difference on both sides.

## Ledger instructions

```sh
python3 -B tests/operation-sequences/sequences.py --traces
```

This compiles the reviewed sources, runs every call on both sides and compares
the ledger instructions. It takes about four minutes. The full command runs the same
comparison.

For each call, the Lean side evaluates the compiled Impact plan and the Rust side
builds the transcript that its checker receives. Both give the field elements of
each instruction in order, and the reason for a refusal:

- `circuit`: the instructions are complete and the circuit refuses the call.
- `ledger`: the ledger refuses the instruction at index `at`.
- `operand`: a value is outside its declared type, so there is no transcript.

The first difference in any field stops the run. `impact-traces.json` pins one
accepted and one refused call of each entrypoint, except the four reads above, with
the digests of the files that produced them. A later run must give the same rows.

Limits of this comparison:

- Lean runs the ledger instructions for `claim` and `authorize`, where
  `ledgerModel` is true. `release` and the token use types that this ledger model does
  not cover. For them, Lean gives the instruction fields and a verdict from the
  circuit and plan constraints. Only Rust runs their ledger instructions.
- The fixture supplies the hash results, and the native run recomputes them. Rust
  supplies the token's call inputs and the generator point. Lean computes the
  curve points and the token's SHA-256 values itself.
- Gas, transcript segments and the match between `release` and `authorize` are not
  part of a row. The composed run checks that match.

## Compare two revisions

```sh
python3 -B scripts/proofs/compare-policy-revisions.py BEFORE AFTER
```

The report covers the three operations above and the six SDK operations with
[recorded agent reviews](../../docs/development/sdk-policy-reviews.json). It
groups each change as policy, premise, observer, coverage, statement, artifact
or approval field, and lists the operations whose earlier approval no longer
applies. Add `--json` for old and new values. Exit code 0 means no change, 1
means a change and 2 means an error.

It hashes the committed sources itself, so an edit still shows when nobody
updated the record. It cannot rebuild emitted files, so compiler changes appear
only after the record's artifact digests are regenerated.

## Limits

- No independent person has reviewed the expectations. Neither command records
  an approval.
- `equivalent-variant` covers these calls only. The [edit checks](../operation-policy/README.md)
  replay the proofs after a preserving edit.
- The native run recomputes every hash result the Lean claim and escrow runs
  use. The Lean mint run uses stand-in curve and hash arithmetic, so its rows
  cover acceptance and public counters. They leave out ciphertexts and memo
  contents.
- The Lean escrow run models child matching and the joint commit. The native run
  uses the real intent assembly.
- The native runs check circuits and state transitions. They create no proof and
  submit nothing to a ledger.
