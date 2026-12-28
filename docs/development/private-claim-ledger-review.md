# PrivateClaim ledger correspondence

> Some results on this page are not confirmed for the current target, Ledger 10.1.0.0-rc.2 with ZKIR 4.0.0-rc.2. They were recorded with an earlier compiler build or an earlier Midnight version, or still need a review. The version of a result is known only where the page names it. The [open list](../compatibility/pending-evidence.json) names each one.

Use this local review to compare a `PrivateClaim.claim` source report with an independently pinned exact artifact certificate. The review leaves the Foundation source profile, strict findings and release decisions unchanged. The historical deployment receipt covers its original source and build only.

The [18 December 2026 development record](private-claim-ledger-review-2026-12-18.json) covers source commit `9d12ae53614e70f1e7179397e6c05ce2f3ed65e1`. The review matched the Foundation source model, the combined functional and privacy proof export, and all three ledger file digests. The record contains public results and digests only. Obtain the authority pin separately for a fresh review.

## Run the review

Prepare a separate authority and candidate through the [exact artifact procedure](private-claim-artifact-certificates.md). Obtain the expected authority file SHA-256 separately from the reviewer. A measurement digest, candidate manifest or previous audit does not supply this pin. Use the authority's toolchain and the matching artifact checker revision. Run Python with assertions enabled.

The first command produces the Foundation source report. Skip this step if you already have the report from the same source audit.

```sh
python3 scripts/proofs/check-private-claim-audit.py --report > "$work/private.json"

python3 scripts/proofs/review-private-claim-ledger.py \
  --authority "$work/authority/authority.json" \
  --authority-sha256 "$reviewed_authority_sha256" \
  --bundle "$work/candidate" \
  --source-report "$work/private.json"
```

The second command writes a JSON report to standard output on success. A rejection exits nonzero. The checker uses a temporary directory under `build/experiments` and removes the snapshot on exit. The authority, candidate and source report stay unchanged.

## What the checker matches

The Foundation validator checks the operation registry, both source proof roles, observer scope, source digests, target profile and the exact ledger files. The ledger manifest is schema v3. Its two operation files are `PrivateClaim.claim.impact.json` and `PrivateClaim.claim.zkir`. The separate `claimRelation.zkir` supports the certificate only. The checker rejects a combined emission with a standalone reference in the ledger plan.

The checker reconstructs the seven-field candidate manifest from the authority and the public build requirements. The canonical bytes must match, including the commit, tree, certificate digest and both false flags. The deployment snapshot retains the certificate, axiom list and kernel replay log under separate digest checks. The artifact verifier reads the candidate as data and freshly checks the certificate against the pinned authority in the Lean kernel. The review ignores any existing `audit.json`.

The certificate model includes the native relations and decoders. The Foundation model covers the source obligations. To compare these different exports, the checker runs `leanexport` on the isolated authority imports using the original source model roots and the source functional and privacy proofs. Both exported hashes must match the Foundation record. The report lists the larger artifact model and base proof closure separately.

## Scope of a successful result

Under hash agreement, decoded native execution implies source success and the specified successor state. Completeness covers canonical inputs with the required hash trace and an unused nullifier. Privacy covers the successful valid public transcript under the specified native implementation and final binding assumptions. The proof excludes failures, timing, proof bytes and logs.

The review identifies five open Foundation roles and four open requirements for this operation. The source report check does not authenticate an author's identity. Independent policy approval, general elaboration and host ABI correspondence, resource admission, bootstrap trust and deployed identity require separate evidence. Both `releaseApproved` and `compiledContractVerified` stay false.

Run the offline controls with `python3 tests/test_private_claim_ledger_review.py`.
