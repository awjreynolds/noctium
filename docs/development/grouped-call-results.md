# A named call result

**A live call with a grouped result does not work in this version.** The
contracts compile and each gives a bundle. But the circuit that returns a
group is a witness circuit, so its bundle holds witness files, and the runtime
refuses such a bundle for the called contract. The call stops before anything
reaches the ledger. The case for the local network has not run.

Declare `yields [receipt := fields(amount : UInt 8, approved : Bool)]`.
Write `let reply := call target.pay(disclose(requested))` and use
`reply.amount` and `reply.approved` in the same scope. The local name is free.
The host checks scalar argument types in order and binds each value under the callee’s parameter name.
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

## One record as the argument

Declare `accepts [order := fields(amount : UInt 8, fee : UInt 8, approved : Bool)]`.
Write `call target.pay({amount := a, fee := f, approved := ok})`. The order in
the source is free. A typed call has no list form for a record: `call target.pay(a, f, ok)`
is refused and the message shows the record form. The low-level claim is a separate path:
`claimContractCall` on a `Bytes32` target with `callCommitment(Contract, Interface, ...)`
still takes `order := fields(a, f, ok)` by position.

One record is the whole argument list. Its fields are `Native`, `Bool` or `UInt`.
A record beside scalars, two records, nested records, bytes and opaque fields
keep explicit claims. So does a field with a nominal UInt type, because a
record input of a circuit cannot declare one yet. An interface with such a
field has no implementation: `noctium_implements` refuses it.

The compiler refuses a missing, unknown or repeated field and a value of
another type. Each message names the argument and lists the expected fields.
`noctium_implements` requires one struct whose fields are all direct scalars, with
the same names in the same order. A unit field or a nested struct is refused, also
when the flat list of values would look the same. The parameter name of the callee is free.

The plan holds `argumentGroup` in the layout, and `arguments` is an object with
one expression per field name. The layout keeps the order of the fields for the
commitment. The interface digest covers the group, the names, the types and the
order.

Argument names and types are checked before the caller runs, also when the guard
skips the call. A record entry is called with a record: the host binds each value by
name to the record in `callInputViews` of the authenticated callee plan.

A circuit without witness calls or private state compiles with `--emit ledger`
alone. Its bundle then holds no host witness, which a callee may not have.
`scripts/replay-native-220.py committed --update` writes the compiled plans that the
host tests read, and tests/GroupedCallFixtures.lean refuses them when they differ from the compiler.

## Pending local ledger case

This case waits until the runtime accepts the bundle of PaymentTarget.pay.
Then emit ledger artifacts from tests/GroupedCallResults.lean for the Ledger 10
RC profile and prepare the standard native_composition caller and callee bundles
for PaymentVault.forward and PaymentTarget.pay with their pinned manifest
and parameter digests. Run `scripts/grouped-call-localnet.sh results` to start
`grouped_call::grouped_payment_finalizes_and_refuses_changed_receipts`.
The test expects a payment of 7, rejects 9 or a false approval in the caller
claim, then proves and submits the typed call and checks both finalized states.

For a record argument emit tests/GroupedCallArguments.lean, prepare
OrderVault.forward and OrderTarget.pay in the same way and run
`scripts/grouped-call-localnet.sh arguments`. Compile both contracts with `--emit ledger` only. It starts
`grouped_call::grouped_order_finalizes_and_refuses_changed_fields`, which also
changes each field of the record on the callee side and expects a refusal.
Neither case has run on a ledger.
