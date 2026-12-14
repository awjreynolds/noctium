# Funded registry and vault public audit

Run `python3 scripts/proofs/replay-eligibility-escrow-funded.py` from the
roadmap worktree. The script builds both pinned relations, creates a disposable
development node, funds and finalizes the registry deployment, vault deployment,
and one ordered `release` then `authorize` call. A separate Rust test process
audits the public bundle while the node is still live. The script tears down the
node, relay, network, and transient build bundles on exit.

The retained `build/experiments/eligibility-funded/public-bundle.json` contains
only signed ledger transaction bytes, public finalized receipts, state bytes,
and the replay height for each transaction. It does not contain the DUST seed,
owner witness values, prover keys, or host journal. The script also retains a
short `receipt.json`, `funded.log`, and `audit.log` under the same directory.

The auditor takes pinned source revision, manifest digests, circuit and impact
digests, official SRS digests, and verifier-key digests from the local build.
The replay supplies the observed contract addresses, transaction and intent
IDs, inclusion block, and both poststate digests. The auditor derives identities
from signed transaction bytes and checks the canonical node observation. It
verifies the bundles with `artifacts::verify`, regenerates
the two verifier keys from the exact circuits and SRS, and compares the
installed `authorize` and `release` slots in deployment and final states. For
each signed transaction it derives a public transaction reference and asks the
live node for the canonical finalized receipt. It checks the two final states
against the node's finalized state view. The audit rejects altered genesis,
profile, manifest, verifier key, operation slot, inclusion hash, and poststate
digest controls.

This is a public audit of one synthetic DUST run on a trusted disposable
development node. Its source and artifact pins come from the local build. The
run does not certify a second author's build, a public network, or consensus
outside the selected node.
