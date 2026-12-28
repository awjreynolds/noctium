# PrivateClaim source-model pins

> Some results on this page are not confirmed for the current target, Ledger 10.1.0.0-rc.2 with ZKIR 4.0.0-rc.2. They were recorded with an earlier compiler build or an earlier Midnight version, or still need a review. The version of a result is known only where the page names it. The [open list](../compatibility/pending-evidence.json) names each one.

The [current model pin](../../proofs/PrivateClaimVerification.model.sha256) is the
SHA-256 of the exported PrivateClaim source model. The export and both source
proofs are checked with:

```sh
python3 scripts/proofs/check-private-claim-audit.py --report
```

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
