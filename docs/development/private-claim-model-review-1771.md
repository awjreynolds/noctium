# PrivateClaim native pair

> Current qualification needs evidence from R6-a. See the [pending records](../compatibility/pending-evidence.json) before using the historical results.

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
