# Host evidence by build

This is a reading of retained evidence for [#99](https://github.com/awjreynolds/noctium/issues/99)
and [#2673](https://github.com/awjreynolds/noctium/issues/2673), not a qualification run.
The machine-readable [table](host-evidence.json) has 48 rows: 12 demands for
each of four host records. Rust has two separate runs; neither is discarded.
Only Rust, Node and Chrome count. A field can show a reported outcome without
proving the outcome happened. A row gives no current release credit.

## The build comparison

The two conformance reports name manifest
`3dcb0b502bd0508dd002aa7917321acaf49c1ecb237967a6320f482669e57739`.
Hashing the retained [manifest](../development/sdk-scalar-bundle-manifest.json)
gives exactly that digest. Its circuit and verifier entries, and the two
explicit fields in the recovery record, agree with [the state fixture](../../tests/fixtures/scalar-witness/states.json):

| Item | SHA-256 |
| --- | --- |
| Circuit | `338e14c842cdbbb50fbde5d702f94077bb45c5227a6de839d055ea16cbf56720` |
| Verifier key | `181c4c1f190500676438a6b401ca2ab6146c58e835c3b431669b825f199e2e14` |
| State fixture's manifest | `a5bff46aeeb92bd2be3098cc30d84c5aac9edd8c2809a1cfac8b39f7058f4563` |

The fixture manifest and recorded run manifest differ. The manifest file is
a retained build record, not a newly built bundle: the
[current rebuild record](../development/sdk-module-rebuild-current.json)
says pending. We use the fixture pin as the comparison baseline, and
"same circuit and key, older bundle" means the prior run names the same pair
but a different bundle digest from that baseline. This does not determine
the chronological order of the two bundles or establish a new current build.

The Rust source digest in its conformance record is
`6a221515ea30f53515972c400c543d39e9eb5518dbe14f27c5a7da30a16a2597`;
at commit `77191826a` the source inventory computes
`c5e8313e8a05ff4f67d241a05d86cbabfd5eaed154e9b4a2e83defc63e75baaa`.
Node's old source digest and the one at that commit are respectively
`b776d9e26c153e3d9118203d0245f96a42b60e91d2a66895e0b846ce3c35aa90` and
`e03f8c6f948a756b046b5b63d445764a1c656011adcd030a8842185ce9da2f7a`.
Their source inventories differ as well (164 versus 410 files, 212 versus 462).
The table does not hold the two digests of that commit, because each change of a host changes
them. The check computes them when a row could be "current".
The recovery receipt does not carry a comparable host source inventory.
The recorded compiler digest is old; the current emission identity requires
Lean/Lake and was not measured here. No row is current.

## Demand by host and record

"Older bundle" abbreviates the precise verdict above. A dash means no
distinct field for the demand in that record. The JSON records the exact
field paths, SHA-256 of each field's canonical JSON, build digests, operation,
reason and replay command.

| Demand | [Rust conformance](../development/host-conformance/rust.json) | [Node conformance](../development/host-conformance/node.json) | [Rust recovery](../development/k7-host-recovery-receipt.json) | [Chrome recovery](../development/k7-host-recovery-receipt.json) |
| --- | --- | --- | --- | --- |
| Package | — | Older bundle: archive and binaries | — | — |
| Generated files | — | — | — | — |
| App hash | — | — | — | — |
| Callbacks | Older bundle | Older bundle | Older bundle: sequence | Older bundle: count |
| Approval refusal | — | — | Older bundle: flag only | Older bundle: flag only |
| No submission after refusal | — | — | — | — |
| Normal reply | — | — | — | — |
| Lost reply | Older bundle | Older bundle | Older bundle | Older bundle: flag only |
| Finality | Older bundle | Older bundle | Older bundle | Older bundle |
| Restart | — | — | Older bundle: journal flag only | Older bundle: worker flag only |
| Stale write | — | — | — | — |
| One private update | — | — | Older bundle | Older bundle |

There are 19 older-bundle rows, 29 no-result rows, zero current rows.
A stale witness request does not prove stale-writer refusal. A denial flag
does not prove no submission after denial. A one-broadcast recovery tells
us nothing about the denied attempt. A package archive digest is not a
generated-file inventory. The receipts record finality; this check does not
reconfirm a block or independently validate a proof.

## Other linked evidence and missing records

The [TypeScript replay](../development/typescript-sdk-replay.md) describes
normal and lost acknowledgement runs, package comparisons, callbacks,
cancellation, worker restart and competing writers on older Ledger 9
builds, including the two Linux jobs linked under "Linux qualification
results". Those are historical, not current ScalarWitness records. The
page names [the pair-build record](sdk-pair-builds.json), but all four
entries are null here. The page's constructor, inspection, scalar,
PairWitness, PairCallArguments and PairCaller readback JSON records report
native readbacks, not a host transaction and not a common installed app hash.
The
[run review](../development/sdk-scalar-run-review.json) remains unsigned.

The [counter replay](../development/typed-witnesses.md#private-counter-recovery-on-ledger-10)
links [a different, Rust-only retained record](../development/private-counter-finality.json)
for PrivateStateCounter.advance. It records two recovered calls at r2 and
r3; it has a different circuit and manifest. The map and counter sections
describe Node and Chrome runs but supply no checked-in host receipt for those
runs on this base. Neither establishes ScalarWitness approval, normal reply
or stale writer.

The [PrivateClaim replay](../development/private-claim-receipt-replay.md)
and [26 December record](../development/private-claim-hosts-all-2026-12-26.json)
cover PrivateClaim.claim, not ScalarWitness. The Rust record reports proof
verification and wrong-secret refusal, and explicitly says no transaction
was submitted. It does not include Node or Chrome. It cannot fill a
ScalarWitness host demand. These other operations need their own current
bundle identity and host reports before their results can enter the table.

## Compare with the open evidence list

[Pending evidence](pending-evidence.json) names the two conformance reports
(R9d-All), recovery record (R14), and bundle manifest (R8-rebuild) as
held source awaiting reading. All remain unconfirmed here. No record in
the 48 rows changes from open to current or from current to open. Reading
the linked historical pages is not a substitute for their missing build
records.

## What a developer can rely on

Rust: the retained conformance and recovery records describe one matching
circuit/key and a recovered finalized development call, but the build and
source are stale. Node: the older conformance record describes callbacks,
one recovered transaction and final state, but does not show all the
generated app, approval and private-update demands. Chrome: the older
recovery receipt reports a worker restart and one private exchange, but
there is no current conformance report and the remaining demands need
a new run.

## Repeat

Run the offline check: `python3 -B scripts/check-host-evidence.py`.
The [host instructions](../development/host-conformance.md#run-the-hosts)
give the environment and parameters for
`python3 -B scripts/proofs/replay-sdk-hosts.py --host rust` and
`python3 -B scripts/proofs/replay-sdk-hosts.py --host node`.
For Rust and Chrome recovery use the exact command in
[typed-witness-qualification](../development/typed-witness-qualification.md#record-the-rust-and-chrome-recovery).
For normal and lost replies in both JavaScript hosts see the
[qualification replay](../development/typescript-sdk-replay.md#run-the-check).
Those commands need native tools; none was run here.
