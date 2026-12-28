# BoundedScalars.apply finalized operation audit

> Some results on this page are not confirmed for the current target, Ledger 10.1.0.0-rc.2 with ZKIR 4.0.0-rc.2. They were recorded with an earlier compiler build or an earlier Midnight version, or still need a review. The version of a result is known only where the page names it. The [open list](../compatibility/pending-evidence.json) names each one.

Run `python3 scripts/proofs/replay-bounded-scalars-finality.py` from the repository
root. The retained source pin differs from `examples/BoundedScalars.lean`.
A current run needs a renewed source review. The replay targets
the `midnight-ledger-10-zkir-4.0.0-rc.2` target. It checks exact source, profile,
compiler manifest, ZKIR, Impact, K9 SRS, and regenerated verifier-key digests
before assembling and verifying the bundle.

The funded test uses synthetic DUST on a disposable development node. It
constructs the initial `total = 0` state. A native `prepare` for `expected =
509`, `left = 255`, `right = 255` succeeds, but its relation check fails. No
transaction is submitted for that negative case. The test verifies that the
initial tagged state is still zero after deployment. It then proves and funds
the `expected = 510` call, checks its finalized receipt, and decodes the tagged
poststate as `total = 510`.

A separate read-only Rust test process runs while the node is live. It takes
the public signed deployment and call transaction bytes, public receipts, and
tagged states. It derives transaction and intent identity from the signed
bytes, checks canonical finalized inclusion against the live node, regenerates
the K9 verifier key, and compares the installed `apply` operation map in both
states. It also compares the final tagged state with the node's finalized
state view. Altered genesis, profile, bundle manifest, verifier key, operation
slot, inclusion, and poststate controls must fail.

The script retains `build/experiments/bounded-finality/public-bundle.json`,
`receipt.json`, `funded.log`, and `audit.log`. The public bundle contains signed
transaction bytes, public receipts, state bytes, and replay heights. It has no
witness, seed, prover key, wallet credential, or host journal. The script
removes its temporary build directory and owned node, relay, and network on
success and failure.

A passing run covers one build and one synthetic call on a trusted disposable
development node. The 509 control establishes pre-submission rejection, not a
finalized rejection receipt. The run does not establish independent build
reproduction or public-network consensus.

The committed [receipt](bounded-scalars-funded-receipt.json) records a Ledger 10 run with
ZKIR 4.0.0-rc.2, inclusion at height 8 and a final total of 510. A fresh
run against the current compiler still needs evidence.
