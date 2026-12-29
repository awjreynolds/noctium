# A named call result

**A live call with a grouped result does not work in this version.** The
contracts compile and each gives a bundle. But the circuit that returns a
group is a witness circuit, so its bundle holds witness files, and the runtime
refuses such a bundle for the called contract. The call stops before anything
reaches the ledger. The case for the local network has not run.

Declare `yields [receipt := fields(amount : UInt 8, approved : Bool)]`.
Write `let reply := call target.pay(disclose(requested))` and use
`reply.amount` and `reply.approved` in the same scope. The local name is free.
The host checks argument types in order and binds each value under the callee’s parameter name.
The callee returns a record named `receipt` with the declared member names,
order and types. A one-member group still needs its projection.

The caller has one private opening followed by one private wire per member.
The claim commits to the opening, ordered argument fields and ordered result
fields. Reusing a projection reads the same wire. The projection_binding
theorem ties each indexed reference to the corresponding private input.
claim_order gives the commitment preimage. Neither theorem establishes
hash injectivity or ledger acceptance.

The runtime checks the authenticated callee plan and key. A single struct view
must cover all physical results in order. Generated physical names stay local
to the callee. Each scalar leaf must round-trip through its Native carrier.
The host checks nominal UInt paths, names and maxima. The existing typed
preparer still takes one site. A false guard supplies private zeros and skips
resolution. Nested records and packed byte views fall outside this layout.

## Grouped arguments

Keep one argument position per declared interface value. Expand a group once
in interface order, preserving member identities, disclosure and guard scope.
Record logical members and their physical positions in the authenticated
layout. Match those positions against the callee input view before supplying
values. Reject missing, duplicate, extra, reordered or differently typed
members before evaluation. The commitment uses physical fields once.

The host will accept a named record. Reject missing, unknown or repeated
member names and list the offending names. Use the checked view to expand
the record in ABI order. Keep explicit claims until the separate grouped
argument work lands after the file splits.

## Pending local ledger case

This case waits until the runtime accepts the bundle of PaymentTarget.pay.
Then emit ledger artifacts from tests/GroupedCallResults.lean for the Ledger 10
RC profile and prepare the standard native_composition caller and callee bundles
for PaymentVault.forward and PaymentTarget.pay with their pinned manifest
and parameter digests. Run `scripts/grouped-call-localnet.sh` to start
`grouped_call::grouped_payment_finalizes_and_refuses_changed_receipts`.
The test expects a payment of 7, rejects 9 or a false approval in the caller
claim, then proves and submits the typed call and checks both finalized states.
