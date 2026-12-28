# PrivateClaim native pair

> Some results on this page are not confirmed for the current target, Ledger 10.1.0.0-rc.2 with ZKIR 4.0.0-rc.2. They were recorded with an earlier compiler build or an earlier Midnight version, or still need a review. The version of a result is known only where the page names it. The [open list](../compatibility/pending-evidence.json) names each one.

The [Foundation profile checker](../../scripts/proofs/check-foundation-source-profile.py)
pins the Impact plan and the relation of `PrivateClaim.claim`:

| Artifact | SHA-256 |
| --- | --- |
| `PrivateClaim.claim.impact.json` | `5a6bef6b852869ba7e8ea63f7c73eccaf7daefe1208baa08742a9439d1869a0b` |
| `PrivateClaim.claim.zkir` | `5eff684bae68dafcd4cee2037e1368c39e84e1f7af3d40188d4bb14226b59eb2` |

These are the current Foundation checker pins. The command emits the current-target
files, checks the source proofs and prints their digests. The CI workflow runs it.

```sh
python3 scripts/proofs/check-private-claim-audit.py --report
```

The check covers the source proofs and the emitted bytes. It does not extend the
source proof to native preservation or establish specification approval.
