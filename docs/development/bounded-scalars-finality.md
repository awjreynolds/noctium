# BoundedScalars.apply finalized operation audit

Run `python3 scripts/proofs/replay-bounded-scalars-finality.py` from the roadmap
worktree. The replay emits the current `examples/BoundedScalars.lean` source for
the Ledger 9.1.0.1 and ZKIR 3.2.1 target. It checks exact source, profile,
compiler manifest, ZKIR, Impact, K7 SRS, and regenerated verifier-key digests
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
the K7 verifier key, and compares the installed `apply` operation map in both
states. It also compares the final tagged state with the node's finalized
state view. Altered genesis, profile, bundle manifest, verifier key, operation
slot, inclusion, and poststate controls must fail.

The script retains `build/experiments/bounded-finality/public-bundle.json`,
`receipt.json`, `funded.log`, and `audit.log`. The public bundle contains signed
transaction bytes, public receipts, state bytes, and replay heights. It has no
witness, seed, prover key, wallet credential, or host journal. The script
removes its temporary build directory and owned node, relay, and network on
success and failure.

The evidence covers one build and one synthetic run on a trusted disposable
development node. The 509 control establishes pre-submission rejection, not a
finalized rejection receipt. The run does not establish independent build
reproduction or public-network consensus.

## Local exact-head replay, 2026-12-14

The same replay passed at committed head
`9dee0546230078ebe3780a44bb79cd4a2378447d`. The runner imported the
unchanged replay script and set only its output directory to
`build/experiments/101-finality/run-9dee0546-958a7f75`. It checked that the
bundle's `compilerRevision` equalled the head before and after the run. The
fresh disposable node finalized the 510 call at height 14. The public state
hash was `6b5cd44e91cc4ce2d2f52374224e967b662e9594f6e332d4e91ebfe7181d3ad8`.
The 509 statement failed before submission. The read-only audit matched the
installed verifier key and canonical receipt inclusion, then rejected nine
altered identity, inclusion, deployment-slot, and poststate cases.

The local public bundle has SHA-256
`6087daaf430597e667308b9904cdbd3f3bda9a386b4b1c1fdbcf89f16c9a6526`.
Its receipt report has SHA-256
`7253b874610df1d7c524feacb7b367cb2c8d5ca144543380018805a613b3d0fc`.
The replay script and Rust audit harness matched the bytes committed at that
head. The output contains public transactions, receipts, states and logs. The
owned node, relay and network were removed after the run.

This replay establishes the bounded finalized operation. Issue #101 also
requires independent builders, claim and composition routes, and target
upgrade qualification.
