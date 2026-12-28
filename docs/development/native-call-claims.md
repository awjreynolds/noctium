# Native call-claim references

> Some results on this page are not confirmed for the current target, Ledger 10.1.0.0-rc.2 with ZKIR 4.0.0-rc.2. They were recorded with an earlier compiler build or an earlier Midnight version, or still need a review. The version of a result is known only where the page names it. The [open list](../compatibility/pending-evidence.json) names each one.

Swift, Kotlin/Android and standalone C/C++ hosts are [paused until after 1.0](paused-hosts.md). Their results apply only to the recorded targets. Node still uses the shared C ABI.

Results here that name Ledger 9 or ZKIR 3.2 come from
[an earlier target](../guide/README.md#the-target-profile). The commands use the current one.

The direct contract entrypoint path supports Midnight's call-claim operation:

```lean
claimContractCall(target, entryHash, disclose(commitment))
```

`target` and `entryHash` have type Bytes32. `commitment` is a Native field.
The operation records a reference to another call. It does not execute a remote
witness provider or construct a complete transaction. The ledger generates the
claim's sequence number from its current claim set.

Lean emits one checked Impact operation with nine activity groups. Rust expands
the pinned ledger's `kernel_claim_contract_call!` macro. The same guard applies to
all nine VM operations. The operation targets the kernel effects map, not a
contract state field. Address, entrypoint hash, commitment and private control
dependencies require explicit authorized disclosure before reaching this sink.

## Binding input and output

Midnight's communication commitment hashes the opening followed by the flattened
call input and output fields. The scalar example uses the existing Native hash:

```lean
disclose(transientHashNativeVector([
  opening, argument, expectedBalance,
  cast(Native, expectedCount), cast(Native, expectedEnabled)]))
```

These fields match `NativeReturns.advance`: one committed Native argument and
Native balance, UInt64 count and Bool return values. The entrypoint hash comes
from the official `EntryPointBuf.ep_hash()` domain. The commitment does not bind
alignment metadata or a type schema, so callers must also select and validate the
callee's interface. Passing a field reference alone does not establish this
payload binding.

### Check the call payload against a declared interface

Use `callCommitment` to let Lean read an earlier contract declaration's
committed argument and return types. The [typed caller](../../tests/TypedCallArguments.lean)
binds a Bool, Bytes33, UInt, Jubjub values, a Secp256k1 field and Bytes0:

```lean
claimContractCall(target, entryHash,
  disclose(callCommitment(TypedCallArguments, "store", opening,
    [flag, payload, score, point, scalar, field, empty],
    [expectedTail, expectedScore, expectedApproval])))
```

Lean checks both lists in interface order and emits the same native field
encoding as the callee. Each expression evaluates once, including Bytes0
expressions that can fail without contributing a field. The opening and
payload retain their privacy until the caller explicitly authorizes release.
The SDK matches the claimed address and entrypoint hash to the actual callee.
The compile-time contract name selects a schema.

The native test assembles both source-generated calls and rejects an altered
expected result. Source checks reject a mismatched type or argument count.
The checked expression supports scalar and fixed-byte arguments and results.
For a named aggregate result, supply its label and the fields in the checked
layout order. Scalar results stay positional among the scalar returns.

```lean
claimContractCall(target,
  disclose(callCommitment(Codec, "inspectPayment", opening, [],
    [payment := fields(amount, approved, false, true, 1,
      byteAt(expectedMemo, 0), byteAt(expectedMemo, 1)),
     approved, expectedMemo, flags := fields(false, true)])))
```

The compiler matches each label once against the declared callee. It checks
the field count and the Native, Bool, UInt, byte and enum-tag leaf types.
Enum payload slots use their canonical Native representation. The compiled
call evaluates and commits the values in the callee's physical return order,
including when aggregate groups appear elsewhere in the source list.
An empty aggregate still needs its label and contributes zero fields.

The native test assembles a caller and callee with two aggregate results, a Bool
and fixed bytes. Changing the amount from 300 to 299 produces a checked caller
whose claim fails to match the callee. Bundle selection still needs a trusted
manifest and the deployed verifier. The ledger commitment authenticates the
result fields, with schema selection supplied by the source interface and trusted
callee bundle.
For the payment frame, the two trailing bytes must be zero. Noctium refuses a frame with nonzero padding. Compact accepts it.
[Payment example](../../examples/AggregateSerialization.lean) · [Native test](../../runtime/tests/aggregate_serialization.rs)

### Claims from native circuit helpers

An effectful `Helpers.Program` declaration may issue `.claimContractCall`
with a Bytes32 address, Bytes32 entrypoint hash, and Native commitment. The
native contract entrypoint evaluates the three terms in that order. Each
term's checks run before the claim. The branch condition and private
operands require disclosure at the public claim sink. Pure helper
declarations reject a reachable claim, including through a nested helper.

Compact 0.38.0 compiles a guarded call inside an internal helper and rejects
the same case with an undisclosed target. Noctium's fresh native replay
assembles the guarded scalar call with its checked callee. Changing the
selector, address or expected return makes assembly reject. The disabled
branch records no claim. [Lean fixture](../../tests/ContractCaller.lean) ·
[Native test](../../runtime/tests/native_composition.rs) ·
[Compact source](../../tests/compact/HelperContractCall.compact)

The plain pair driver supplies marker 9, balance 10 and count 0 directly. The registry driver initializes its caller from the route and admin commitment but supplies stored 1 directly for each callee. Neither run proves a constructor produces those supplied states.

The [single-transaction run](native-composition-receipt.json) finalized at block 391. The caller stayed unchanged. The callee recorded balance 13 and count 1. Swapping proofs failed.

### Share a named call interface

A named interface lists the argument and return layouts for provable contract
entrypoints. Declare each implementation before using the interface at a call.

```lean
noctium_interface BalanceUpdate where
  entry store accepts [amount : UInt 8] yields [stored : UInt 8]
end

noctium_implements BalanceContract implements BalanceUpdate
```

Pass the implementing contract and interface to the qualified commitment form.

```lean
claimContractCall(target,
  disclose(callCommitment(BalanceContract, BalanceUpdate, "store", opening,
    [proposedAmount], [expectedStored])))
```

The compiler checks entry names, field order, scalar types and aggregate
grouping. Source labels belong to each declaration. A caller uses the
interface's labels for grouped arguments and results. The contract
implementation uses its own labels. The qualified form uses the existing
native commitment and the declared operation's selector. It still requires the
call commitment to cross the normal disclosure check.

The [payment example](../../examples/AggregateSerialization.lean) uses a named
interface for two grouped returns and two scalar returns. The native test
assembles the compiled caller and callee and rejects a changed result. The
[Compact oracle](../../tests/compact/NamedInterface.compact) checks
matching declarations and incompatible signatures against the pinned compiler.
Run `python3 tests/compact/contract-interfaces.py /path/to/compactc` with
Compact 0.38.0.
[Compact contract types](https://docs.midnight.network/compact/reference/compact-reference#contract-types)

The payment caller and callee emit byte-identical ZKIR and Impact plans to the
direct-call version. Finalized calls need evidence on Ledger 10.

The [stateful pair fixture](../../tests/ContractInterfaceComposition.lean)
passes a grouped `UInt 8` and `Bool` through a named interface. The caller
reads the callee address from a ledger cell. The [recorded settlement](named-interface-stateful-composition-receipt.json)
does not establish finality for the default build. Both ZKIR hashes match,
but the caller and callee Impact plans differ from the receipt. Their
SHA-256 prefixes are `50eb3f28` and `8aa6a354`, versus `f055208e` and
`1edf602f` in the receipt. The finality claim is withdrawn pending a new
settlement with the default artifacts.
The native rows for the call, interface and kernel claim still need evidence.

With Compact 0.38.0 and runtime 0.23.0, the grouped `readPair` comparator
returned `[7n, true]` and stored `saved = 7n` in memory.

### Route a call through a typed contract reference

Use `ContractRef BalanceUpdate` for a circuit input, scalar Cell, root scalar
List element, or field of a named record stored in a root Cell or List. The
compiler retains the declared interface when reading a Cell or taking a List
head. Each address uses the existing Bytes32 encoding.

```lean
read route as target
let stored := call target.store(proposedAmount)
```

The interface supplies the method selector and ordered argument and result
types. For unit methods, write `call target.close()`. Use a disclosed local
reference for a private target. The compiler generates the claim and reserves
the opening and result wires. A skipped branch never resolves the callee.

The [guarded example](../../tests/ContractCaller.lean) writes the disclosed
result to the caller's marker. Run `scripts/proofs/replay-prepared-move.sh`
with a disposable development node, `NOCTIUM_LOCALNET_RPC` and published
`MIDNIGHT_PP` parameters. The test proves both branches and checks both
finalized contract states after reopening the transaction store.
Run `node tests/compact/guarded-call.mjs "$COMPACTC" "$COMPACT_RUNTIME"`
with the Compact 0.38.0 executable and runtime 0.23.0 package directory
to compare results, claim counts and callee lookups.

With the localnet feature, use `noctium_native_prepare_call` or the Node,
Swift and Kotlin `PreparedCall` constructors on a worker thread. Supply UTF-8
JSON descriptor bytes, JSON input bytes and raw caller and callee proving
parameters. The descriptor has `abiVersion` 1, `endpoint`, `policy` (the native
NetworkPolicy), `ttl` (absolute seconds), `caller` and optional `callee`.
Each operation needs `address` (lowercase hex), `bundleDirectory`,
`trustedManifestSha256` and `proofParametersSha256`. Pin both hashes
independently of the supplied files. A skipped site accepts empty callee
parameters and an absent callee descriptor. Pass only source inputs.

Read the session summary with `noctium_native_advance` or `summary()`.
The summary contains the pinned height and block and the action count. The
declared caller outputs are private. Read them with
`noctium_native_private_request` and the private result functions, or with
`outputs()` in the Node SDK. The bytes are a JSON object, or `null` for a call
that returns nothing. The private token ends when the session is released or
taken. The SDK buffer is a copy that the caller clears. Do not log it.
The Swift and Kotlin classes return only the summary. Preparation does not submit. The Rust host consumes
`take_prepared_call` once for funding and submission. Release unused sessions
with `noctium_native_free`, SDK close or Swift deinitialization. This path
supports one witness-free site with a unit or scalar result. For a pair
without private writes, keep the transaction record and trusted digest in
separate storage. Recover by observation only, including after an uncertain
send. Private writers still require their journals.

For a record field named `target`, `read route as stored` binds
`stored_target` with its declared interface. A record write or List push
checks every typed field against the destination's interface.

The [typed reference fixture](../../tests/TypedContractReference.lean) and
[Compact comparison](../../tests/compact/typed-contract-reference.mjs) exercise
scalar and record Cell and List routing. The same fixtures cover an
`echo` method that accepts and returns a `ContractRef`. Noctium checks the
declared interface on both sides of the call while the native ABI carries
the usual 32-byte address. An implementation with a raw or wrong-interface
argument or result fails the interface check. The typed caller also checks
its supplied arguments and expected results before lowering. Native call
assembly matches the returned address and rejects a substituted argument
or expected result.

A Bytes32-keyed Map record or List of records also retains the declared
interface. The paired fixtures store a reference and route `update(7)` through
each layout. Native assembly rejects an absent key, the wrong target, and the
wrong selector. Both layouts also work under two Bytes32 Map keys. The
native checker rejects missing owner and bucket keys independently.
Record-key Maps preserve interfaces in both key and value fields. The paired
fixtures store different addresses in the key and the value. Native assembly
calls the value's `update` method through a root record-valued Map, a root
scalar-valued Map and a record-valued Map under a Bytes32 parent. The source
checker rejects a key reference from a different interface.

The funded case deploys the checked root Map state and calls `update(7)`
through the stored value. The harness rejects a changed target, method selector
and expected result before proving. The [finalized call](typed-reference-record-key-localnet-receipt.json) left the caller unchanged and stored 7 in the callee.
[Funded test](../../runtime/tests/native_composition.rs)

A method's nominal UInt parameters and results keep their declared types
through a `ContractRef` call. The compiler checks each field before building
the commitment. Two aliases with the same width still require an explicit cast
between them. Both compilers reject a same-width wrong alias in the matched
method signatures. Native assembly uses the same UInt8 representation for
the checked call.
[Compact fixture](../../tests/compact/NominalInterface.compact) · [Native checker](../../runtime/tests/nominal_contract_interface.rs)

### Bind the entrypoint and read the address from a registry

The two-argument form derives the entrypoint selector from the same declared
operation used to check the commitment. The [typed caller source](../../tests/TypedCallArguments.lean)
reads a public `Bytes32` registry cell before claiming the call.

```lean
read route as target
claimContractCall(target,
  disclose(callCommitment(TypedCallArguments, "store", opening,
    [flag, payload, score, point, scalar, field, empty],
    [expectedTail, expectedScore, expectedApproval])))
```

Lean hashes the public operation name during compilation using Midnight's
domain and emits a literal selector. The runtime checks the address from the
current registry cell, the selector and the call commitment together. The
native case checks the selector against `EntryPointBuf::ep_hash`, runs a
secret-authorized registry rotation, assembles a call to the second deployment
address and rejects the stale address and a wrong operation. [Midnight selector implementation](https://github.com/midnightntwrk/midnight-ledger/blob/a2b30128ca4b660b73a068e29b56b48ede8c9a74/onchain-state/src/state.rs#L912-L918) · [SHA-256 standard](https://csrc.nist.gov/pubs/fips/180-4/upd1/final)

The native proof SDK checks each selected bundle against the verifier installed
at its address and operation. The routed calls before and after a registry
update finalized at heights 404 and 410. The [registry rotation](native-registry-receipt.json) finalized at 407. The second route stored 200.

### Require the immediate contract caller

Read an address from public state and require the ledger to authenticate it as
the immediate parent of this call. The [protected callee](../../tests/ContractCaller.lean)
uses this guard before changing its balance.

```lean
read permitted as parent
requireContractCaller(parent)
```

Lean binds the tagged contract address to the Impact transcript. The ledger
derives the caller from the matching parent call. A user address with the
same bytes still fails the contract variant check. Conditional checks use
`when` and the existing disclosure analysis for both the address and the guard.
[Ledger caller semantics](https://docs.midnight.network/relnotes/compact/toolchain-0.35.0#the-caller-of-a-circuit-is-available-to-the-circuit)

Rust applications prepare direct entrypoints with `prepare_with_context` and
the prospective parent address. `assemble_checked_calls` compares it with the
actual parent in the assembled call forest before proving. A root call and a
different parent fail this check. This path authenticates the parent address.
The pinned ledger does not supply a parent operation name to the callee.

In-process checks reject a missing caller, a user address with identical bytes,
and a host-supplied parent that differs from the call forest. The inactive
guard skips all three Impact operation groups and the five caller value fields.
The [parent guard](native-caller-receipt.json) finalized at height 420 with callee balance 13.

## Assemble a native call forest

The Rust SDK takes prepared calls in ledger execution order through
`assembly::assemble_checked_calls`. Each call has a circuit, an initial
`QueryContext`, an entrypoint and a fresh private communication opening. The
helper replays each program from its supplied context and checks the resulting
state and effects. It uses Midnight's partitioner to split guaranteed and
fallible operations across the forest.

Every recorded claim must match a later call's address, entrypoint hash and
communication commitment. Commitments must be distinct, and each callee has
at most one incoming claim. The ledger's sequencing check enforces sibling
order and transcript causality. The intent carries both transcript sections
and the private proof preimages. The helper checks each reconstructed preimage
and activity schedule against its circuit. Key locations use
`<hex-address>:<entrypoint>` so equally named operations at different
addresses have separate resolver entries.

The focused case assembles `NativeCallClaims.claim`, its claimed
`NativeReturns.advance` callee and an independent call to another address
in one intent. It checks the ordered calls and the committed Native argument.
Missing, reversed and wrong targets, duplicate commitments and preloaded
effects reject. When the claim guard is false, the caller assembles by itself.
Source guards reject private addresses, hashes, commitments and control without
release.

The result is a private, unbalanced intent. Applications supply the initial
contexts. [Committed scalar and fixed byte arguments](committed-returns.md#native-call-arguments)
use the native input ABI, including private source parameters from readable
hosted witness circuits. Checked aggregate parameters from structured witness
sources also use the ABI. The caller names the argument group and supplies each
leaf in layout order. The callee binds the group to its typed provider input.
Automatic bundle discovery remains open. The compiler lowers claim statements
inside helper bodies, as checked by `tests/ContractCaller.lean`. The reference
state interpreter still rejects active call claims.

In the hosted pair-argument fixture, the provider receives the typed record and
returns a private reply. This hosted case still needs a finalized call. The [aggregate composition](native-aggregate-composition-receipt.json) finalized K9 and K10 proofs at height 444. Both states stayed unchanged. Exchanged proofs failed.

## Reproduce a strict block-time callee claim

`StrictTimeCaller.claim` names the checked `StrictTimeCallee.observe` interface.
The callee returns `blockTimeBefore` and `blockTimeAfter` at cutoff 10. The
caller commits to both return values with one private communication opening.
Both calls use the same prospective block time. The focused checker assembles
the two calls in execution order, compares below, equal and above cutoff, and
assembles the parent alone when its claim guard is inactive. It rejects a
changed expected return and replay of the below-cutoff callee execution with
an at-cutoff context. This is an in-process checked intent, without a funded
ledger transaction.

```sh
lake env lean --run NoctiumMain.lean compile tests/StrictBlockTimeCall.lean \
  --target profiles/midnight-ledger-10-zkir-4.0.0-rc.2-target.json --emit ledger \
  --output build/experiments/1770-block-time-call/native
"$COMPACTC" --feature-ledger-10 --skip-zk tests/compact/StrictBlockTimeCall.compact \
  build/experiments/1770-block-time-call/compact
mkdir -p build/experiments/1770-block-time-call/compact/node_modules/@midnightntwrk
ln -s "$COMPACT_RUNTIME" \
  build/experiments/1770-block-time-call/compact/node_modules/@midnightntwrk/compact-runtime-v2
NOCTIUM_COMPACT_RUNTIME_DIR="$COMPACT_RUNTIME" \
  node tests/compact/strict-block-time-call.mjs \
  build/experiments/1770-block-time-call/compact
NOCTIUM_STRICT_BLOCK_TIME_CALL_DIR="$PWD/build/experiments/1770-block-time-call/native" \
  cargo +1.100.0 test --manifest-path runtime/Cargo.toml --locked \
  --test native_strict_block_time_call \
  strict_callee_result_binds_checked_claim_and_shared_clock -- --ignored --exact
```

## Prove a composed intent


`proof::PreparedComposition::from_intent` freezes the assembled intent.
Pass a host-authenticated ledger snapshot and a `CompositionMaterial` for
each call in intent order. Each selection contains its authenticated public
bundle and trusted proof parameters. The gas of every call follows from the
ledger parameters in the snapshot.
The bundle's verifier key must match the operation installed at the call's
address and entrypoint. These checks precede proof requests.

`prove_locally` uses host-provided entropy. `prove` accepts a host-authorized
proof service. Each proof binds its own call statement and the shared intent
commitment. The SDK verifies every response, attaches the native V4 proofs
and verifies the attached statements again before returning a proved intent.

The focused case generated keys from fresh Lean exports and attached both
proofs to one intent. A snapshot with the caller's key installed for the
callee rejected before proving. The sealed transaction passed the pinned
ledger's in-process verification with fee balancing disabled.

One command generates keys for [the caller](../../tests/NativeCallClaims.lean)
and [the callee](../../tests/NativeReturns.lean), attaches both proofs and runs
the call on a disposable node. It also gives the node the same call with the two
valid proofs exchanged and requires a refusal.

```sh
python3 -B scripts/replay-live-receipts.py --cache PARAMETERS \
  native-composition-receipt
```

## Prove calls with separate witness owners

Each owner prepares its own `CheckedNativeCall` and shares a
`composition_offer`. Offers contain the public VM program, its context,
the operation identity, the communication commitment and the unmerged activity
schedule. The checked inputs, private transcript and communication opening
stay with the owner. The caller in the example needs the callee's commitment
to claim the call. The example publishes the balance change, which reveals the
amount. Each credential preimage stays local. [Lean fixture](../../tests/IndependentComposition.lean)

Each owner sends `CompositionOffer::public_bytes()` through the application's
authenticated channel. The coordinator decodes the offers, then calls
`IndependentComposition::freeze` with their agreed order, a trusted snapshot,
expiry and fresh entropy. The SDK partitions and sequences the calls and
retains the Pedersen opening with the coordinator.

The coordinator sends `CompositionDraft::public_bytes()` to both owners. Each
decodes the draft against its trusted snapshot, rebuilds the partitioned calls,
and checks their digest before approving the call order, binding commitment and
expiry. `prove_call` matches the owner's local execution to its offer and checks
the installed verifier against the authenticated bundle. The coordinator takes
the detached proof bytes and `attach` verifies each proof for its frozen slot.

Ledger proofs bind their individual call statements to the shared Pedersen
commitment. Whole-draft agreement, including expiry and order, belongs to
the host and this SDK workflow. The coordinator and peers see the offered
public execution details. The versioned native encoding has a 4 MiB limit per
offer, a 16 MiB total draft limit and a maximum of 64 calls per draft. Imports
check the profile, canonical encoding, entrypoint and transcript bounds. The
draft also checks the network ID and that the rebuilt public calls match its
digest. Hosts supply authentication, expiry policy and the trusted ledger
snapshot.

Two processes can each generate their credential preimage and communication
opening, fetch their own contract state and prove their own slot. The checks
reject a missing callee, an altered draft digest, a wrong owner slot and replay under a different
intent commitment. The [independent Rust processes](independent-composition-receipt.json) finalized two 2,993-byte K9 proofs at height 363. The caller stayed unchanged and the callee recorded balance 13 and count 1.

One command repeats the funded run with two processes on a disposable node.

```sh
python3 -B scripts/replay-live-receipts.py --cache PARAMETERS \
  independent-composition-receipt
```

### Prove a callee through the C ABI

The [native header](../../runtime/include/noctium_native.h) exposes the owner
side of this protocol. Begin with the authenticated bundle and proof
parameters, the address and trusted ledger snapshot, the private input map
and fresh entropy. Read the public offer from a result token. Approve the
coordinator's draft and pass the exact draft bytes, owner slot and fresh
entropy to prove. The runtime rebuilds the draft, checks the owner slot and
installed verifier, and returns a detached proof. Free the owner and both
result tokens. Hosts authenticate their snapshot and approve the full draft.
The Rust coordinator continues to attach the proofs and submit the intent.

In the C++ run, the callee's test worker passes its inputs and finalized
snapshot to the [linked C++ process](../../runtime/tests/native_composition/cpp_owner.cpp)
over a private pipe. The coordinator receives the public offer and detached
proof. The caller continues to use the Rust SDK. One command builds the C++
process and repeats the run on a disposable node.

```sh
python3 -B scripts/replay-live-receipts.py --cache PARAMETERS \
  composition-cpp-localnet-receipt
```

Durable composition recovery and foreign coordinator APIs remain open.

The linked C++ callee rejects the wrong slot and an altered draft, proves its
own slot. The [Rust and C++ run](composition-cpp-localnet-receipt.json) finalized at height 377 with two 2,993-byte K9 proofs. The receipt does not separately establish refusal of a second proof.

## Fund and observe on localnet

Pass `proved.native()` and `proved.origin()` to `client::BoundTransaction::prepare_proved_call`.
The client compares the ledger parameters and each contract state with a fresh snapshot before funding.
The native DUST adapter funds the call intent in its own fee segment. The
client verifies the sealed transaction and predicts each affected contract
state from the finalized snapshot. `Node::finalized_receipt` checks the exact
extrinsic, one `TxApplied`, the expected call-event count for each address,
and each predicted state at the inclusion block. The receipt exposes the
first call's state and a map of the other finalized contract states.

The composed payment transaction needs evidence on Ledger 10.

The native Rust host controls submission and retries for composed calls.
The single-contract private journal and C/C++ client flow still cover one
operation at a time.

The same command runs the other funded cases. The registry case changes the
stored route between two calls. The caller case checks the parent that the
ledger authenticates.

```sh
python3 -B scripts/replay-live-receipts.py --cache PARAMETERS \
  native-registry-receipt \
  native-caller-receipt \
  typed-reference-record-key-localnet-receipt \
  native-aggregate-composition-receipt \
  native-typed-caller-localnet-receipt \
  named-interface-stateful-composition-receipt
```

## Two-level immediate caller forest

`tests/ImmediateCallerForest.lean` emits three selected-profile entrypoints in
the order A (`ForestRoot.start`), B (`ForestMiddle.forward`), C
(`ForestLeaf.inspect`). The paired Compact fixture supplies A as B's caller
and B as C's caller. Active guards return those contract addresses; inactive
guards return an absent caller. The native checker binds B's observed A and
C's observed B to both public returns and their `seen` Cell writes. It uses
different communication randomness for the A to B and B to C edges, then
assembles all three checked calls. A wrong result at either edge fails claim
matching. Swapping the two child commitments fails claim matching. Giving C
grandparent A as its caller fails the call-forest context check even when the
claimed return is adjusted to match A.

[The Compact program](../../tests/compact/immediate-caller-forest.mjs) checks the
caller contexts and guards. [The native test](../../runtime/tests/native_immediate_caller_forest.rs)
checks the tree. Run both with the pinned Compact compiler and runtime paths:

```sh
lake exe noctium compile tests/ImmediateCallerForest.lean \
  --target profiles/midnight-ledger-10-zkir-4.0.0-rc.2-target.json --emit ledger \
  --output build/experiments/1792-immediate-caller-forest/native
node tests/compact/immediate-caller-forest.mjs \
  "$COMPACTC" "$COMPACT_RUNTIME"
NOCTIUM_IMMEDIATE_CALLER_FOREST_DIR="$PWD/build/experiments/1792-immediate-caller-forest/native" \
  cargo +1.100.0 test --manifest-path runtime/Cargo.toml --locked \
  --test native_immediate_caller_forest \
  two_level_caller_forest_binds_immediate_parents_results_and_effects \
  -- --ignored --exact
```

This is direct checker and assembly evidence. It does not add a three-call
proof or a funded ledger receipt.
