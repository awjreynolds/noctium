# PrivateClaim native pair

The [Foundation profile checker](../../scripts/proofs/check-foundation-source-profile.py)
pins the Impact plan and the relation of `PrivateClaim.claim`:

| Artifact | SHA-256 |
| --- | --- |
| `PrivateClaim.claim.impact.json` | `24dfcc5374cbe947f5418c5f1afb3dbb9a14c7c4a8cdf43b19114c306e8fee1c` |
| `PrivateClaim.claim.zkir` | `8053020c4aad988696b0e22938d14747404646b772e08421d61aa71da779717e` |

This command emits both files for the current target, checks the source proofs and
prints both digests. The CI workflow runs it.

```sh
python3 scripts/proofs/check-private-claim-audit.py --report
```

The check covers the source proofs and the emitted bytes. It does not extend the
source proof to native preservation or establish specification approval.
