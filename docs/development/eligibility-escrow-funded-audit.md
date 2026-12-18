# Funded registry and vault public audit

Run `python3 scripts/proofs/replay-eligibility-escrow-funded.py` from the
roadmap worktree. The script builds both pinned relations, creates a disposable
development node, funds and finalizes the registry deployment, vault deployment,
and one ordered `release` then `authorize` call. A separate Rust test process
audits the public bundle while the node is still live. The script tears down the
node, relay, network, and transient build bundles on exit.

The script reuses the pinned proof parameters and DUST files through
temporary links. The signed transaction bundle, state bytes and build
outputs live in a private directory for the duration of the audit.
After the audit and cleanup succeed, the script atomically replaces
`build/experiments/eligibility-funded/receipt.json`. A failed run preserves
the previous receipt. The script retains no Cargo logs or transaction bundle.

Before proposing a call, each owner compares the hash of its full tagged
snapshot with the corresponding finalized deployment state digest from
the coordinator. The auditor independently decodes the authenticated
deployment and final states. It checks the registry beneficiary, tag and
use flag and the vault registry pointer, locked amount, credit and payee
against the expected ledgers. Controls change beneficiary 7 to 8 and
locked balance 42 to 41. The public bundle omits the private owner offers,
so the auditor relies on the owner processes for the snapshot comparison.

The auditor takes pinned source revision, manifest digests, circuit and impact
digests, official SRS digests, and verifier-key digests from the local build.
The replay supplies the observed contract addresses, transaction and intent
IDs, inclusion block, and both poststate digests. The auditor derives identities
from signed transaction bytes and checks the canonical node observation. It
verifies the bundles with `artifacts::verify`, regenerates
the two verifier keys from the exact circuits and SRS, and compares the
installed `authorize` and `release` slots in deployment and final states.
It decodes the sealed call transaction, checks the vault claim against the
registry call and rebuilds both public statements from the included intent.
It verifies the 87-field vault proof and 40-field registry proof with the
installed verifiers and pinned parameters. The auditor changes the binding and the first active
operation field separately. Each original proof must fail both checks.
The installed-operation check also substitutes the vault verifier under
the unchanged registry slot and requires rejection against the original
deployment and finalized registry states.
The transaction reader rejects crossed expected slots, reversed serialized
calls and a third call. For each signed transaction the auditor derives a public transaction reference and asks the
live node for the canonical finalized receipt. It checks the two final states
against the node's finalized state view. The audit rejects altered genesis,
profile, manifest, verifier key, operation slot, inclusion hash, finality
height and poststate digest controls. A newer finalized head during the
audit is valid. The stored head must still belong to canonical history.

The funded replay builds the same Lean certificates as the offline pair.
After verifying both included proofs, the auditor exports the public
operation groups, statements, communication commitments and binding
metadata from the sealed transaction. Both calls have fully active
programs. The auditor rejects Noops before using the sealed partitions
for preview. The synthetic fixture fixes the openings and registration.

Lean checks the two distinct addresses from the receipt audit, rebuilds
the registry and vault groups, and compares every statement field,
including the shared child commitment and the binding derived separately
for each call. The receipt records `leanVerifiedStatements` only after
both comparisons pass. Each SHA-256 digest covers the ordered scalar
fields encoded as 32 little-endian bytes each, with no length prefix.
The digest identifies a run. Replaying the proof verification requires
the transaction and installed keys, which the temporary audit uses
before cleanup.

This is a public audit of one synthetic DUST run on a trusted disposable
development node. Its source and artifact pins come from the local build. The
run does not certify a second author's build, a public network, or consensus
outside the selected node.

## Repeat run at 4ed93393

The [second public receipt](eligibility-escrow-funded-4ed93393.json) records
one synthetic development intent included and finalized at height 11. The
live audit above checked both installed operations, both proofs and both
finalized states. The owner snapshot, direct state and vault-key substitution checks
were added after this run. The post-finality checks retried each operation locally
against paid state. They do not demonstrate an additional on-chain rejection.

Run the compact comparison from the repository root.

```sh
python3 -B scripts/proofs/compare-funded-escrow-receipts.py \
  --historical docs/development/eligibility-escrow-funded-receipt.json \
  --fresh docs/development/eligibility-escrow-funded-4ed93393.json \
  --fresh-sha256 06ca3df63838b32be5bda42d0d05178e53b5ed6d8ba17154e4ed7ebbcb3930a9
```

The comparison checks both file digests and 23 stable fields, including
runtime identity, circuit pins, statement widths and recorded retry outcomes.
Only the live audit verifies proofs and queries the ledger. Neither receipt
establishes independent authorship or production deployment.

## Owner and installed-state checks at bd1a92cc

The [third receipt](eligibility-escrow-funded-bd1a92cc.json) records a
separate synthetic intent finalized at height 11. Both owner snapshot hashes
matched the finalized deployments. The independent audit checked both
entering and paid ledgers, rejected the substituted verifier, wrong
beneficiary and wrong locked amount, and verified both included proofs.

Run `python3 -B tests/test_compare_funded_escrow_receipts.py` to check
all three receipt digests, the two repeat revisions and distinct transaction,
extrinsic and intent IDs. Each repeat agrees with the original on 23 fields.
