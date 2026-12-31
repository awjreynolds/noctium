# PrivateClaim source-model pins

> Some results on this page are not confirmed for the current target, Ledger 10.1.0.0-rc.2 with ZKIR 4.0.0-rc.2. They were recorded with an earlier compiler build or an earlier Midnight version, or still need a review. The version of a result is known only where the page names it. The [open list](../compatibility/pending-evidence.json) names each one.

The [current model pin](../../proofs/PrivateClaimVerification.model.sha256) is the
SHA-256 of the exported PrivateClaim source model. The export and both source
proofs are checked with:

```sh
python3 scripts/proofs/check-private-claim-audit.py --report
```

## Review of 30 December 2026

An AI review compared the exported models of `PrivateClaim.claim` and `BoundedScalars.apply` with those of the earlier pins,
[from the commit of the pins](https://github.com/awjreynolds/noctium/commit/fcd902ded) to the one with the new pins. No person reviewed them, and
this is not an independent audit.

| What was compared | Result |
| --- | --- |
| Proposition of `decoded_execution_sound`, and soundness and completeness of `BoundedScalars.apply` | One token differs in each. It selects the text of a fault |
| Definitions below them | Moved or renamed, other fault texts, new limits and fields that these two contracts do not reach, and the comparison row below |
| Axioms | The same: `propext`, `Classical.choice`, `Quot.sound` |
| Emitted circuits, plans and manifests | The same bytes |

One definition changed its meaning. A comparison row now holds only when both operands fit its width. Soundness assumes that the rows
hold, so for another circuit it can now say less. For `BoundedScalars.apply` it says the same:
[`circuit_rows_agree`](../../proofs/BoundedScalarsModelReview.lean) proves that both forms accept the same assignments, because the circuit
bounds each compared value in a row of its own. `PrivateClaim.claim` has no comparison row.

## Superseded pins

An earlier review accepted this pair, which later compiler changes superseded:

| Superseded export | SHA-256 |
| --- | --- |
| Source model | `a438a564143b83dd5b584a1c15fcae4060e2a8feefcc84cf12529afc9ddfab7e` |
| Source proofs | `ea76d0be327ee20976b89d218e4468e14132c988f864652514991894ee8907ce` |

`test_rejects_private_claim_report_with_superseded_reviewed_exports` in the
[profile tests](../../tests/test_foundation_source_profile.py) requires the profile
checker to refuse a report with the old model, and a report that pairs the current
model with the old proofs.

The check covers functional behaviour and successful-only privacy under the
declared policy. It does not establish native preservation, deployed identity or
independent policy approval.
