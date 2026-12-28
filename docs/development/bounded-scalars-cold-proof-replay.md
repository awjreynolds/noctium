# Cold offline replay of BoundedScalars.apply

> Some results on this page are not confirmed for the current target, Ledger 10.1.0.0-rc.2 with ZKIR 4.0.0-rc.2. They were recorded with an earlier compiler build or an earlier Midnight version, or still need a review. The version of a result is known only where the page names it. The [open list](../compatibility/pending-evidence.json) names each one.

The replay uses the optimized relation from Noctium revision
`a275680540164310e554aea9ccc4f93ffdfe93ad`, which added the
[offline proof test](https://github.com/awjreynolds/noctium/blob/a275680540164310e554aea9ccc4f93ffdfe93ad/docs/development/bounded-scalars-proof-binding.md).
It uses the Ledger 9.1.0.1 and ZKIR 3.2.1 target profile. The lockfile pins
`midnight-ledger-v9` 1.0.1 at `a2b30128ca4b660b73a068e29b56b48ede8c9a74`
and the `zkir-321` backend to `midnight-zkir` 3.2.0 at
`7a51b3385bbf4bce3604df87a7c70867c9ab43c0`.

The two earlier builders shared one physical host. They matched on 15 fields. This comparison does not establish independent reproduction on Ledger 10.

## Current source audit

The [Ledger 10 audit](../../tests/bounded-scalars-audit-evidence.json) records a separate run. Follow the [offline proof procedure](bounded-scalars-proof-binding.md#reproduce) to check the current relation and its public inputs.
