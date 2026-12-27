# Candidate policy records

Two records describe what an operation should do and bind the description to
exact sources, theorems and emitted files.

- [Private one-time claim](../../docs/development/private-claim-policy-candidate.json)
- [Confidential token mint](../../docs/development/confidential-token-mint-policy-candidate.json)

Both are unapproved candidates. No independent person has reviewed them, and
their open questions need an owner's answer.

```sh
NOCTIUM_PROOF_JOBS=2 python3 -B tests/operation-policy/edits.py claim
NOCTIUM_PROOF_JOBS=2 python3 -B tests/operation-policy/edits.py mint
```

Each command rebuilds the record's identities, then applies source edits in a
temporary directory. Add an edit name, such as `skip-epoch-check`, to run one
edit. The claim takes about a minute. The mint compiles 62 modules for the
record and most of them again for the rename. It took ten minutes on a busy
laptop.

| Edit | Behaviour | Parts of the record which change |
| --- | --- | --- |
| Claim: rename `leaf` | Kept | Source digest |
| Claim: rename `storedRoot` | Kept | Source, all three artifact and all six model digests |
| Claim: remove the unused-nullifier check | Changed | None. `effects_reject_recorded` fails and the second call succeeds |
| Mint: rename `valuePoint` | Kept | Source digest and `mint.witness.control.json` |
| Mint: skip the credit epoch check | Changed | None. `mint_run_stale_epoch` fails and the repeated epoch succeeds |

A preserving edit may change only `sourceSha256`, `artifactSha256` and each
theorem's `modelSha256`. Behaviour, admitted inputs, observers, exclusions,
assumptions, questions, propositions, axioms, theorem order, target profile and
approval fields must stay the same. Any future approval covers the old digests
only, so changed digests still need a new review.

## Limits

- These commands check theorem text, definitions and axioms in the compiled
  Lean sources. Replay in an empty kernel covers only the theorems also listed
  in the [corpus](../proof-corpus/README.md).
- The claim's `storedRoot` rename also edits two proof files which quote the
  name. The policy file stays untouched.
- The mint proofs pin the source line of the supply write. An edit above it
  which adds or removes a line fails them, even when behaviour is unchanged.
- The call traces use fixed public inputs and stand-in hashes or curve
  arithmetic. They show a difference between two source versions. They do not
  run the native checker. The [operation sequences](../operation-sequences/README.md) do.
