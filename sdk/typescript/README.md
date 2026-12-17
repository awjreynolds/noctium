# Portable TypeScript API

This package defines the shared client boundary for [#2669](https://github.com/awjreynolds/noctium/issues/2669).
Run `npm ci` and `npm test` here with Node 24. Both strict TypeScript projects check
the same [consumer](test/consumer.ts). One loads Node declarations and the other
loads browser declarations. The consumer models a binding for
[ScalarWitness.claim](../../tests/WitnessSource.lean). Compiler generation and
host execution have separate acceptance tests in the [SDK plan](../../docs/ROADMAP.md#one-typescript-client-for-nodejs-and-browsers-g5).

## Contract boundary

A host supplies an adapter for one contract entrypoint and an authenticated
target. The generated binding identifies the expected profile, contract and
entrypoint. `connect` checks their names, SDK v1, native ABI v1, typed witness
protocol v2 and requested capabilities before returning a frozen method set.
The host obtains its identity from authenticated artifacts. Name checks alone
give no proof of artifact identity.

| Capability | Methods | Completion |
| --- | --- | --- |
| read | read | Typed public ledger view |
| prove | prove | Verified public intent and result, before funding |
| transact | deploy, submit | Finalized receipt following any required private commit |
| recover | recover | Resolve the original attempt using its durable journal |

The [control ABI](../../runtime/include/noctium_control.h) handles witnesses.
The [native client](../../runtime/include/noctium_native.h) owns proof and
transaction checks. Adapters translate requests into typed callbacks and
correlate replies with the exact pending request, operation, schema, capability
and attempt. Callbacks return values only. Keep private arguments, journal
contents and witness timing inside the trusted host. Never log them as public
progress. Use separate host-selected network and wallet providers. Require
explicit funding and signing decisions and fresh host entropy where requested.
An approval authorizes a request. Only the runtime validates its checked reply.

The host persists journal revisions atomically. After submission, cancellation
of a wait leaves the transaction outcome uncertain. Return an `SdkError` with
code `uncertain` and the attempt ID for recovery. Resume observation instead of
resubmitting. Report conflicts separately from rejection. Before submission
cancel the operation, discard staged writes and release host resources.

## Value mapping

| Lean value | Application value |
| --- | --- |
| Unit, Bool | void result or null payload, boolean |
| UIntRange, Native, scalar | bigint with the declared exclusive bound, decimal text only at transport |
| Fixed bytes, opaque bytes | Uint8Array copied at the boundary, exact width for fixed bytes |
| Opaque string | string without normalization |
| Record, tuple | readonly named fields, readonly positional tuple |
| Vector, list | readonly array in source order, validate declared length or limit |
| Map, set | readonly array of readonly key/value tuples, readonly array of values in ledger iteration order |
| Maybe | Optional with presence bit and payload, including the inactive payload |
| Either | readonly record with a boolean isLeft and both left and right payloads |

Generated codecs must reject unsupported shapes, invalid lengths and out-of-range
values. Keep public and private inputs separate. Export only explicit public
results and ledger fields. A private input never becomes public by inclusion in
a TypeScript object.
