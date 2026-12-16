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
installed verifiers and pinned parameters. Each proof must fail if only
its binding field changes. For
each signed transaction it derives a public transaction reference and asks the
live node for the canonical finalized receipt. It checks the two final states
against the node's finalized state view. The audit rejects altered genesis,
profile, manifest, verifier key, operation slot, inclusion hash, finality
height and poststate digest controls. A newer finalized head during the
audit is valid. The stored head must still belong to canonical history.

This is a public audit of one synthetic DUST run on a trusted disposable
development node. Its source and artifact pins come from the local build. The
run does not certify a second author's build, a public network, or consensus
outside the selected node.
