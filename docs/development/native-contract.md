# Source-driven native contract workflow

> Current qualification needs evidence from R7-c, R9b. See the [pending records](../compatibility/pending-evidence.json) before using the historical results.

Results here that name Ledger 9 or ZKIR 3.2 come from
[an earlier target](../guide/README.md#the-target-profile). The commands use the current one.
Steps that run a ZKIR 3.2 tool or checker do not accept current output.

Noctium's compiler is Lean. The [native Rust runtime](native-rust-runtime.md) executes its emitted plan and the [Rust assembler](native-assembler.md) constructs real native intents from retained authenticated bundle bytes. Neither execution nor assembly requires Node. The [C client ABI](native-client-abi.md) exposes proofs, source witnesses and private-state journals.

New native applications should start with the [Rust client](native-client.md), which integrates [proof construction](native-proof-api.md), funding, signing, submission, finalized receipt validation and durable recovery. The [full host-neutral transaction ABI](https://github.com/awjreynolds/noctium/issues/61) remains separate work.

The [local claim guide](local-claim.md) deploys and calls the private claim on a local network with one command.


## Compile the actual Lean source

Place a target requirement before the contract declarations in any source file that needs a specific profile.

```lean
set_option noctium.requiredTarget "midnight-ledger-10-zkir-4.0.0-rc.2"
```

The option applies to the source file being compiled. A library may declare a
requirement that also applies to its importers.

```lean
noctium_require_target "midnight-ledger-10-zkir-4.0.0-rc.2"
```

The command records the requirement in the compiled Lean module. Every declared
requirement in the import closure must match the selected profile, in both
`noctium check` and `noctium compile`. A mismatch identifies the requiring
module and fails before artifact publication. Unknown names fail at the
declaration. [Target requirement CLI checks](../../tests/source-target-requirement.sh)

Use `noctium_require_source_api` to declare a compatible Noctium Lean source API
version. [Source API versions](source-api-versions.md) · [CLI checks](../../tests/source-api-requirement.sh)

```sh
lake build
export CARGO_TARGET_DIR="$PWD/runtime/target"
cargo build --manifest-path runtime/Cargo.toml --locked --bin noctium-assemble --bin noctium-runtime
npm ci --prefix scripts/zkir --ignore-scripts
.lake/build/bin/noctium compile examples/PrivateClaim.lean --output build/native-claim/source
node scripts/zkir/claim-config.mjs build/native-claim/inputs.json
export MIDNIGHT_PP=/path/to/public/parameters
"$CARGO_TARGET_DIR/debug/noctium-assemble" \
  build/native-claim/source/PrivateClaim.claim.impact.json \
  build/native-claim/source/PrivateClaim.claim.zkir build/native-claim/artifacts \
  --metadata build/native-claim/source/noctium.json \
  --chain-params build/native-claim/ledger.params \
  --config build/native-claim/inputs.json --ttl-unix "$(($(date +%s) + 3600))"
```

`ledger.params` holds the tagged ledger parameters of the target chain. The indexer returns them as `block.ledgerParameters`.

The config generator uses publicly known development values: secret 42, campaign 9, siblings 17 and 23, and directions false and true. It computes the public root and nullifier through the official Native-field Poseidon implementation. It also defines the five invalid cases for the harness. The compiler source defines the hash domains and relation. The config file supplies example data only.

The parameter directory holds `bls_midnight_2p9` for this circuit, under the name that the ledger library uses. The assembler compares the file with that library's digest and never downloads it.

## Emitted artifacts and validation

The [assembler page](native-assembler.md) describes the inputs, the checks and the output directory. Witness-bearing files use mode 0600. Keep the directory private. Each assembly randomizes the deployment address, so keys, address, state and intents must stay together.

`noctium-runtime DIRECTORY --check-deployment` checks a directory before its files are submitted:

- compares the plan and the circuit with the digests in `noctium.json`;
- makes the prover and verifier keys again from that circuit and compares both files;
- compares the initial state, the deployment intent and its address with the plan and that verifier key;
- compares the call intent with the address, the entrypoint and a circuit check of its own preimage;
- rejects every case in `negativeCases` and a repeat of the accepted call.

`noctium.json` is not signed, so its producer stays trusted. Submit from a copy that nothing else writes.

These checks work without a chain. The second command needs a fetched contract state:

```sh
"$CARGO_TARGET_DIR/debug/noctium-runtime" build/native-claim/artifacts --check-deployment
"$CARGO_TARGET_DIR/debug/noctium-runtime" build/native-claim/artifacts \
  --check-state observed-state.bin --expect-rejection
```

Each negative case names its expected `reason`. The top-level `replayReason` covers both replay and `--expect-rejection`. Both settings default to `circuit`. Use `state_transcript` for a spent nullifier or a state mismatch during execution. The checker prints the matching public reason and fails on any other error.


## Checkpoint a ledger transcript

Use `checkpoint` between ledger effects. A guarded checkpoint contributes a
native marker only when its guard is true. Disclose a private guard before
using it, since the marker changes the public transcript.

```lean
write firstMark := 1
when enabled checkpoint
write secondMark := 2
```

A successful Lean reference run produces the same final cells with or without
the marker. The pinned Ledger runtime uses the marker to partition the
transcript. With the fixture's bounded dismissal budget, the guaranteed
prefix writes `firstMark` and the fallible continuation starts at the
checkpoint. [Midnight checkpoint semantics](https://docs.midnight.network/compact/reference/ledger-adt#checkpoint)

The [Compact oracle](../../tests/compact/checkpoint.mjs) checks both guarded
paths. The [native test](../../runtime/tests/native_checkpoint.rs) reads the
actual emitted ZKIR and Impact plan, checks the ordered marker and rejects a
changed marker.

Ledger 10 finalized the deployment at height 482 and the active checkpoint at 485. Both states matched the predicted bytes. The circuit used K9 and 29 rows.
[Localnet receipt](native-checkpoint-localnet-receipt.json)

The [guarded checkpoint calls](guarded-two-checkpoints-localnet-receipt.json) both returned 3. One emitted two markers and the other emitted one.

### Finalize and recover a checkpoint prefix

The [timed fixture](../../tests/NativeCheckpointPartial.lean) prepares a call
before its cutoff and submits the signed bytes after the cutoff. Its ordered
suffix writes make the continuation exceed the live Ledger 10 guaranteed
budget. The Rust SDK checks the actual split before submitting.

The pinned node finalized `TxPartialSuccess` at block 25. Replay showed
segment 0 and the funding segment succeeded, and call segment 1 failed.
`firstMark` advanced to 1 and `secondMark` stayed at 0. The finalized
contract bytes matched the guaranteed-prefix prediction exactly. Reopening the
durable journal kept the synthetic private write staged and disallowed both
resubmission and private CAS.
[Retained localnet receipt](native-checkpoint-partial-localnet-receipt.json)

The [Rust test](../../runtime/tests/native_checkpoint_partial.rs) repeats this
run on a disposable node. One command compiles the contract, makes the keys and
runs the test:

```sh
python3 -B scripts/replay-live-receipts.py --cache PARAMETERS \
  native-checkpoint-partial-localnet-receipt
```

## Use a ledger set

A set stores each member as a key with a native `Null` value. Declare a
top-level set with `set registered : Bytes32`, or a map of sets with
`tree groups : Native => Set Bytes32`. Use ordinary keyed `insert`,
`member` and `remove`. Read the cardinality with `size`, test emptiness with
`isEmpty`, and clear the selected set with `reset`.

Inserting a member twice preserves cardinality. Removing an absent member
preserves the set. A nested call must initialize its parent path first.
Resetting one nested set leaves neighboring sets intact. A guarded
inactive read uses the usual zero or false value without traversing
the guarded path. As with map keys, explicitly disclose any private
input used to select a public ledger key.

The [Lean example](../../tests/NativeSet.lean) and
[Compact oracle](../../tests/compact/native-set.mjs) cover Bytes32
members under a Native/Field parent key.
[Midnight Set reference](https://docs.midnight.network/compact/reference/ledger-adt#setvalue_type)

For a Bool/UInt16 record member under a Bytes32 owner, the paired
[Lean fixture](../../tests/GuardedNestedRecordSetMember.lean),
[Compact oracle](../../tests/compact/guarded-nested-record-set-member.mjs), and
[native checker](../../runtime/tests/guarded_nested_record_set_member.rs)
compare present and absent records across two owners. An inactive query of a
missing owner returns false without changing state. The active query rejects
the missing path, and the native relation rejects a flipped public result.

The native VM and ZKIR checker replayed the Compact transitions with fresh
Lean artifacts. The read-only `isEmpty` case produced the same public
transcript for two different nonempty cardinalities. The Rust SDK
finalized the deployment at height 313 and the first insertion into both sets at 316 on Ledger 10. The state matched the prediction. The circuit used K9 and 313 rows. The remaining differential cases ran
off chain. SDK host enumeration remains separate. [Native fixture](../../runtime/tests/native_set.rs) · [Localnet receipt](native-set-localnet-receipt.json)

In the [fixed-byte Set](root-fixed-byte-record-set-localnet-receipt.json), removing the first member preserved the member differing in a late byte. The [nominal record Set](nominal-field-record-set-localnet-receipt.json) reported membership in order as false, true and false.

## Read the ledger caller

`readCaller as (present, isContract, contractId, userId)` binds two
Boolean flags and two `Bytes32` addresses. A contract caller sets both
flags and fills `contractId`. A user caller sets only `present` and
fills `userId`. An absent caller or inactive guard yields false flags
and zero bytes. A private guard needs disclosure.

The native ledger context supplies the caller. The Impact plan checks
the presence, tag and active address against the ZKIR statement. A
different ledger caller fails the same transcript check. The Rust SDK
ordinary-call path prepares an absent caller. For a top-level user call,
`prepare_call_with_unshielded_caller` derives the address from a snapshot
and one selected coin. Pass `proved.native()` and `proved.origin()` to
`prepare_unshielded_caller`. The client checks the parameters, contract state and
coin against a fresh snapshot and requests signing through a funding
adapter with explicit caller support. [Midnight caller semantics](https://docs.midnight.network/compact/reference/ledger-adt#caller)

[Lean fixture](../../tests/NativeCaller.lean) ·
[Compact oracle](../../tests/compact/caller.mjs) ·
[Native checker](../../runtime/tests/native_caller.rs)

The contract and user variants run in the native VM and the Compact runtime.

A composed call finalized on a local Ledger 10 node. The parent bound the
child's four typed caller results through the communication commitment and
stored the child-reported contract address. The finalized value matched the
parent's address. A mismatched expected address failed assembly before
submission. [Lean fixture](../../tests/NativeCallerComposition.lean) ·
[Composed caller receipt](native-typed-caller-localnet-receipt.json)

A signed user call takes exactly one coin, whatever its token. The call spends
the coin and returns the same amount to the same owner.

The ledger limits how much work a transaction may cause before its fee is
certain, and the chain's parameters set that limit. The coin and its signature
count toward it.

The runtime counts them when it splits the call, so the whole call can end up
in the fallible part. `FailedInPart` then reports a call that failed there.

The [signed user call](native-user-caller-localnet-receipt.json) used K9 and 166 rows. The [failed claim](failed-user-call-localnet-receipt.json) returned `FailedInPart`. [Claim fixture](../../tests/UserClaim.lean)

After such a failure, the contract keeps the state that it had. The user gets the full amount back as a new coin and loses the Dust fee. The old coin is spent, so select a coin again from a fresh snapshot before a retry. This can happen when another transaction changes the contract first.

In the two records, the finalized `observe` call and the failed claim ran in the fallible part. Only offline tests cover a user call in the guaranteed part, before the fee.

[Lean fixture](../../tests/NativeUserCaller.lean)

## Bound a UInt128 read

```lean
cell totalSupply : UInt 128
```

A UInt128 cell stores one 16-byte atom. Constructors, writes and transcript reads
use this width. Default builds retain all range checks. [State layout](state-layout.md)

The native fixture reads and writes zero and the UInt128 maximum in both
directions. An inactive zero write preserves maximum state and its guarded read
returns zero. Plan admission rejects a field-aligned typed push to the cell.
The pinned ledger parser rejects 2^128 for the 16-byte atom.
The VM rejects a field-aligned cell even when it carries the same number.
The paired Compact 0.38.0 fixture confirms constructor zero, a maximum write,
disabled and enabled zero writes, typed two-UInt128 returns, unchanged sibling
state, and rejection of 2^128 before the retained maximum changes.
[Lean fixture](../../tests/ByteAlignedUInt128Cell.lean) · [Native fixture](../../runtime/tests/uint128_fab_read.rs) · [Compact fixture](../../tests/compact/ByteAlignedUInt128Cell.compact) · [Compact replay](../../tests/compact/byte-aligned-uint128-cell.mjs)

The opt-in `--ledger-read-bound Contract.entrypoint` build accepts an
unguarded read from a UInt128 cell or a fixed-byte record Map on
the ZKIR 4.0.0-rc.2 profile. The two cases derive bounds from the exact
ledger read. [Fixed-byte record lookups](byte-storage.md#opt-in-bounds-for-fixed-byte-record-lookups)

For a UInt128 cell, choose the operation by its fully qualified name and emit
ledger artifacts.
The selected operation must satisfy the checked scalar relation decoder.

```sh
lake exe noctium compile tests/UInt128BoundProbe.lean \
  --target profiles/midnight-ledger-10-zkir-4.0.0-rc.2-target.json --emit ledger \
  --ledger-read-bound UInt128BoundProbe.readSupply --output build/uint128-bound
```

The compiler removes the corresponding range instruction after matching the
exact public input and Bytes(16) Popeq group. The metadata records the cell,
input and encoding for the verifier premise. The Lean theorem compares both
exact decoded relations under the premise supplied by the typed Ledger read.
Key generation must use the optimized ZKIR for that operation.
[Optimization fixture](../../tests/UInt128LedgerReadBound.lean) · [Ledger acceptance evidence](https://github.com/awjreynolds/noctium/issues/408)

## Reset a ledger cell

`reset cellName` writes the canonical default of the cell's declared scalar
type. Use `when flag reset cellName` for a conditional reset. The usual
public-state disclosure and sealed-cell checks apply, and a following read
sees the reset when execution takes the guard. The compiler lowers the reset
as a typed write through the existing Impact path.

[The Lean fixture](../../tests/NativeCellReset.lean) and
[the Compact fixture](../../tests/compact/CellReset.compact) exercise seeded
UInt64, Native/Field, Boolean and Bytes4 cells. Run the
[native checker fixture](../../runtime/tests/native_cell_reset.rs) with
`NOCTIUM_CELL_RESET_DIR` pointing to fresh Lean ledger outputs.
The scalar fixture covers both guard outcomes. Aggregate Cell defaults and
other type combinations need separate equivalence evidence.

Ledger 10 finalized the seed, the inactive reset and the active
reset. The inactive call preserved the exact
finalized bytes. The active call wrote the canonical UInt64, Field, Bool and
Bytes4 defaults. The `clear` circuit used K9 and 143 rows.
[Finalized receipt](native-cell-reset-localnet-receipt.json)

An ordinary checked record Cell with two Native fields resets both fields
to zero. The native checker and Compact 0.38.0 agree on both guard outcomes
and preserve marker 37. The native checker rejects a sealed Cell and a
mismatched declared schema. Finalized calls need evidence on Ledger 10.
Other aggregate layouts remain open.
[Lean fixture](../../tests/FlatRecordCellReset.lean) ·
[Compact oracle](../../tests/compact/flat-record-cell-reset.mjs) ·
[Native checker](../../runtime/tests/flat_record_cell.rs)

A combined contract seeds a Bool/UInt16 Cell and a Bool/Bytes4/UInt16 Cell
through matching Lean and Compact constructors. The [funded calls](mixed-record-cell-reset-localnet-receipt.json) preserved the state with the guard off and cleared both Cells with the guard on.
[Lean fixture](../../tests/MixedRecordCellReset.lean) ·
[Compact oracle](../../tests/compact/mixed-record-cell-reset.mjs)

## Record standalone token mints

```lean
when enabled mintShielded(domain, disclose(amount))
when enabled mintUnshielded(domain, disclose(amount))
```

Both effects take a 32-byte domain and a `UInt 64` amount. The domain, amount
and guard must be public or explicitly disclosed. Active effects accumulate by
domain in separate shielded and unshielded mint maps. Accumulation beyond
`UInt 64` fails. The ledger derives each token type from the issuer address
and domain. These effects record issuance. A transfer or settlement requires
its own ledger effects and transaction outputs.

The [Lean fixture](../../tests/NativeStandaloneMints.lean) and
[Compact reference fixture](../../tests/compact/StandaloneMints.compact)
exercise guarded minting, separate effects and the accumulation limit.

The [two-domain mint](shielded-mint-totals-localnet-receipt.json) finalized at height 668 with totals of 19 and 3. The contract state stayed unchanged.

## Mint an unshielded token to a tagged recipient

`mintUnshieldedTo` records the native mint and spend claim, then binds the
token color derived from the executing contract and domain. The amount is
`UInt 64`. The Boolean recipient tag selects `ContractAddress` or
`UserAddress`.

```lean
when enabled mintUnshieldedTo(domain, amount, isContract, recipient) as mintedColor
return color : Bytes32 := mintedColor
```

Self-credit applies when the recipient is a `ContractAddress` equal to the
current contract. A skipped mint binds zero bytes and leaves settlement
effects empty. Private amounts, recipients and control require explicit
disclosure before use in the public ledger.

The [Lean fixture](../../tests/NativeUnshieldedMintRecipient.lean),
[Compact reference](../../tests/compact/UnshieldedMintRecipient.compact),
and [native checker](../../runtime/tests/native_unshielded_mint_recipient.rs)
cover self-contract, other-contract, same-bytes user and inactive calls.
The native checker also rejects a changed recipient tag.

For a proved user-tagged mint, Rust callers use
`BoundTransaction::prepare_unshielded_mint` with `proved.native()`,
`proved.origin()` and their chain, funding and
signing adapters. It derives the exact recipient, amount and custom token
from one guaranteed call transcript. The funding adapter receives the
resulting output-only offer, and signing preserves it. Native ledger validation
checks the proof and matching output before submission. Self-credit uses
ordinary transaction preparation.

The [contract-tagged mint](native-unshielded-recipient-mint-localnet-receipt.json) raised the contract balance to 7. A user-tagged mint of 7 to the same recipient bytes left the contract balance at 7.

For a second contract recipient, the host composes `mint` on the issuer and
`acceptMint` on the recipient in one guaranteed intent. The issuer records the
domain mint and a claim tagged with the recipient's contract address. The
recipient records an input for the same color and amount. The ledger matches
these effects before settlement. A claim to a different contract address fails
the ledger spend-claim check. The
[two-contract receipt](native-unshielded-other-contract-mint-localnet-receipt.json)
records both finalized balances and the signed transaction identifier.

## Read the current contract address

`readSelf as own` binds the executing contract's `Bytes32` address.
`when enabled readSelf as own` produces zero bytes when inactive. A
private guard needs disclosure before it controls this public read.
The compiler encodes the query-context address as a native Impact read
and binds its two byte limbs in ZKIR. [Midnight self reference](https://docs.midnight.network/compact/reference/ledger-adt#self)

The address comes from the contract execution context. This allows a
caller-dependent entrypoint to use the callee's own address alongside
the separate caller value. Native replay against a different address
fails the equality check. [Lean fixture](../../tests/NativeContractAddress.lean) ·
[Compact oracle](../../tests/compact/contract-address.mjs) ·
[Native checker](../../runtime/tests/native_contract_address.rs)

Ledger 10 finalized the active call and stored the
target's deployment address in `lastAddress`. The inactive call finalized
with the same contract state bytes. The native checker also rejects
wrong-address replay and a changed address output. The `identify` circuit
used K9 and 138 rows. [Finalized receipt](native-contract-address-localnet-receipt.json)

## Derive token colors

`nativeToken()` returns the canonical all-zero color. `tokenType(domain, address)` takes a Bytes32 separator and explicit contract-address bytes. Compact 0.38.0 and Noctium both hash the padded `midnight:derive_token` opening, the separator, and the address bytes in that order. This qualifies the standalone color operations and their native Bytes32 ABI. The matrix tracks nominal address authoring and token settlement separately. [Pinned Compact definitions](https://github.com/LFDT-Minokawa/compact/blob/d542da7d7b9ea109ecf73f44eca43e7bdeedcc56/compiler/ledger-10/standard-library.compact#L111-L113)

The Compact oracle and fresh ZKIR 3.2.1 relations agree on four vectors, including zero and all-255 inputs. The native runtime rejects 31-byte and 33-byte addresses and byte values above 255. The verified native proof rejects substitution of the separator or address. [Lean source](../../tests/NativeTokenColors.lean) · [Compact oracle](../../tests/compact/native-token-colors.mjs) · [Native checker and proof](../../runtime/tests/native_token_colors.rs)

Compile the fixture with the current Ledger 10 target and `--emit ledger`. Generate the `deriveFor` keys and assemble the public bundle using the pinned parameters. Its K13 proof parameters digest is `d3324910969c4cc54143b8045b649e5c3a4bd5fb7b8f85fe1b770f640ce1c803`. [Bundle assembly](portable-artifacts.md)

```sh
NOCTIUM_NATIVE_TOKEN_COLORS_DIR=PATH_TO_COMPILER_OUTPUT \
NOCTIUM_NATIVE_TOKEN_COLORS_BUNDLE=PATH_TO_VERIFIED_BUNDLE \
NOCTIUM_NATIVE_TOKEN_COLORS_MANIFEST_SHA256=VERIFIED_MANIFEST_DIGEST \
NOCTIUM_NATIVE_TOKEN_COLORS_PROOF_PARAMETERS=PATH_TO_TRUSTED_K13_PARAMETERS \
NOCTIUM_NATIVE_TOKEN_COLORS_PROOF_PARAMETERS_SHA256=TRUSTED_K13_DIGEST \
  cargo +1.100.0 test --locked --manifest-path runtime/Cargo.toml \
  --test native_token_colors -- --ignored
```

## Read a token balance

Use a 32-byte color and a Boolean tag. `true` selects the unshielded balance and
`false` selects the shielded balance for the same color.

```lean
tokenBalance(color, isUnshielded) as amount
tokenBalanceLt(color, isUnshielded, limit) as below
tokenBalanceGt(color, isUnshielded, limit) as above
```

These operations read the balance at the start of the call. A missing token has
balance zero. Exact reads return `UInt 128`. Both strict comparisons accept a
`UInt 128` limit at the source boundary. The pinned Impact VM requires the
actual balance and limit to fit in `UInt 64` when the comparison runs.

Color, tag, comparison limit and any `when` guard are public or explicitly
disclosed. A skipped exact read binds zero. A skipped comparison binds
`false`. The comparison binds its Boolean result to the native transcript.
Use the exact read when the application needs the amount.

The [Lean fixture](../../tests/NativeTokenBalance.lean) and
[Compact reference fixture](../../tests/compact/TokenBalance.compact) use the
same inputs and guards.

For unshielded balance helpers, set the token tag to `true`. Derive inclusive
comparisons from the opposite strict result. With an activity guard, use
`select(enabled, boolXor(below, true), false)` for at least and apply the same
expression to `above` for at most. The false branch preserves the inactive
result. [Lean fixture](../../tests/UnshieldedBalanceHelpers.lean)

Shielded and nonzero cases use simulated starting balances with the pinned
native checker. Finalized calls need evidence on Ledger 10.

The [balance-transition fixture](../../tests/NativeTokenBalanceTransition.lean)
prepares an exact read and two strict less-than comparisons at an unshielded
balance of 17. A separate composed mint and receive call changes the balance to
18. The native query accepts the prepared below-20 comparison because its
result stays true. It rejects the stale exact read and the below-18 comparison
whose result flips. The [funded run](native-token-balance-transition-localnet-receipt.json)
recorded 18 after the call. The
[Compact comparator](../../tests/compact/token-balance.mjs) and the
[native checker](../../runtime/tests/native_token_balance_transition.rs) use
the same values.

## Compare the block time

`blockTimeBefore(deadline) as before` and `blockTimeAfter(deadline) as after`
compare the ledger block time against a `UInt 64` deadline in Unix seconds.
Both are false at equality. A guarded inactive comparison supplies false
without reading the clock. A private deadline or activity condition needs
an explicit disclosure because the native transcript exposes the comparison
operands and activity. [Midnight kernel reference](https://docs.midnight.network/compact/reference/ledger-adt#blocktimelessthan)

`blockTimeAtOrAfter(deadline) as reached` and
`blockTimeAtOrBefore(deadline) as within` include equality. Each uses one native
strict comparison and complements the result only when the read is active.
Finalized calls need evidence on Ledger 10.

The compiler emits native Impact operations to fetch the block time and
bind the Boolean result to the ZKIR statement. The native VM re-evaluates
the comparison against its execution context. If the clock crosses the
deadline and changes a bound result, the transcript fails. The caller
must prepare a new proof for the changed result.

Use `PreparedProof::from_config_in_block` with a prospective ledger
`BlockContext` in the Rust SDK. The native localnet client takes this
context from its checked node snapshot. The low-level
`prepare_with_context` also accepts an explicit query context.
An active comparison fails preparation when no clock is supplied.
The [source fixture](../../tests/NativeBlockTime.lean),
[Compact oracle](../../tests/compact/block-time.mjs) and
[native checker fixture](../../runtime/tests/native_block_time.rs)
check the strict boundaries. A hosted SDK path that does not provide a
block context still requires integration.

Ledger 10 finalized the inactive call and active calls at cutoff zero
and UInt64 maximum. Each exact contract state was unchanged. The receipt
records the oracle results and the observed inclusion times. Native checking covers exact equality and replay
across the deadline. These funded proofs use explicit prospective block
context. The `checkTime` circuit used K9 and 204 rows.
[Finalized receipt](native-block-time-localnet-receipt.json)

## Settle tagged token inputs and outputs

```lean
incUnshieldedInputs(color, received, isUnshielded)
incUnshieldedOutputs(color, sent, isUnshielded)
claimUnshieldedCoinSpend(color, authorized, isUnshielded, isContract, recipient)
```

Each operation records a separate native effect. The ledger verifies these
effects against the transaction's other calls and settlement data.
Use `true` for the unshielded token tag and `false` for the shielded tag.
The spend's recipient tag distinguishes a contract address from a user
address with the same bytes. The compiler refuses a tag that contradicts the
recipient's address type. A value joined from parts of two different contract
addresses still counts as a contract address, although it is neither. Each operand and any guard is public or
explicitly disclosed.

A first entry accepts a `UInt 128` amount. An addition to an existing entry
requires both operands and their sum to fit `UInt 64` in the pinned VM.
The [Lean fixture](../../tests/NativeTaggedSettlement.lean) and
[Compact reference fixture](../../tests/compact/TaggedSettlement.compact)
exercise these bounds and the effects' tagged keys.

The [funded localnet receipt](native-tagged-settlement-localnet-receipt.json)
records a proof which checks that both starting balances are zero, even after
the source records receipt effects. The finalized state contains 17
unshielded-tag units and 23 shielded-tag units of the same color. The native
assembler predicted both balances. The finalized bytes matched the SDK's
ledger replay byte for byte.

The [accumulation fixture](../../tests/NativeTaggedAccumulation.lean) runs
input-only and output-only entries. Each adds 17 and 5 under one token tag,
then 3 under the opposite tag with identical color bytes. It checks that the
other effect side stays empty. The
[Compact comparator](../../tests/compact/tagged-accumulation.mjs) and
[native K9 proof test](../../runtime/tests/native_tagged_accumulation.rs) cover
zero, inactive second addition, one UInt128 value, and an active addition
past the UInt64 sum limit.
[The funded settlement](native-tagged-accumulation-localnet-receipt.json)
finalized a balanced offer. A wrong input amount failed during funding before submission.

To send unshielded tokens, record the output and the recipient's spend claim.
Use `readSelf` to get the ledger-provided contract address. Credit the input
when the recipient has the contract tag and matches that address. The Lean,
Compact and native checker fixtures cover the self-send, a second contract and
a user address whose bytes match the sender. [Lean fixture](../../tests/NativeUnshieldedSend.lean)
[Compact fixture](../../tests/compact/UnshieldedSend.compact)
[Native checker](../../runtime/tests/native_unshielded_send.rs)

The [recipient-collision fixture](../../tests/TaggedRecipientCollision.lean)
sends one color to the current contract, two other contracts, and a user whose
address bytes equal the current contract's. The contract and user claims remain
separate. The pinned [Compact comparison](../../tests/compact/tagged-recipient-collision.mjs)
and [native checker](../../runtime/tests/native_tagged_recipient_collision.rs)
compare four exact claims, a skipped transfer, and a changed public recipient
tag. The [funded transaction](tagged-recipient-collision-localnet-receipt.json) paired the other-contract claims with their receive calls and finalized all four claims and the user output.

The [zero self-send fixture](../../tests/NativeUnshieldedSendZero.lean) checks
three calls through one entrypoint. An active zero send retains the unshielded
token and self-contract recipient keys with value zero in the input, output and
spend maps. An inactive zero send leaves all three maps empty. The active
seven-unit call confirms the original positive behavior. Contract state stays
equal to its empty initial state in all three cases. The pinned
[Compact comparator](../../tests/compact/unshielded-send-zero.mjs) and
[native checker](../../runtime/tests/native_unshielded_send_zero.rs) read the
same [exact tagged entries](../../tests/unshielded-send-zero-compact.json).
Compact rejects a 31-byte recipient. Native preparation rejects a string Bool
and a 31-byte recipient, and native checking rejects a changed bound guard.
The fixture retains the source, Impact plan and ZKIR SHA-256 identities.

```sh
node tests/compact/unshielded-send-zero.mjs "$COMPACTC" "$COMPACT_RUNTIME"
lake exe noctium compile tests/NativeUnshieldedSendZero.lean \
  --target profiles/midnight-ledger-10-zkir-4.0.0-rc.2-target.json \
  --emit ledger --output build/experiments/unshielded-send-zero
NOCTIUM_UNSHIELDED_SEND_ZERO_DIR="$PWD/build/experiments/unshielded-send-zero" \
  cargo +1.100.0 test --manifest-path runtime/Cargo.toml --locked \
  --test native_unshielded_send_zero \
  active_zero_and_inactive_self_send_match_compact -- --ignored --exact
```

## Root record-key Maps on the development ledger

`RecordMapCollections.update` uses flat Bool and UInt16 record keys in a
scalar-valued Map and a flat-record-valued Map. The five finalized calls return sizes 1, 1, 2, 2 and 0 for both Maps. The second call writes the same key and value again, so the size stays 1. The inactive call keeps the exact state bytes, and the reset restores the constructor bytes. [Finalized receipt](record-map-collections-localnet-receipt.json)
[Lean fixture](../../tests/RecordMapCollections.lean)

The [two-parent Map update](two-parent-record-map-funded-localnet-receipt.json) stored code 41 and preserved the sibling values 22 and 99.

One command compiles the contract, makes the keys and runs the test on a disposable node:

```sh
python3 -B scripts/replay-live-receipts.py --cache PARAMETERS \
  record-map-collections-localnet-receipt
```

## Nested typed record-key Maps on the development ledger

`NestedRecordMap` stores a UInt16 value under a flat Bool and UInt16 record key
within each Bytes32 owner bucket. The Ledger 10 development chain
finalized the empty deployment and all seven calls. The strict lookup read 11, and the removal changed the selected
key’s membership from true to false. The finalized data matched native
execution after every call. After removal, the first owner retained 11 and the
second retained 99.
[Lean fixture](../../tests/NestedRecordMap.lean) · [Finalized evidence](nested-record-map-localnet-receipt.json)

Compile with `--emit ledger`. Assemble authenticated bundles in
subdirectories named `initializeOwner`, `upsert`, `lookup`, and `removeMemo`.
The manifest pins are a JSON object keyed by entrypoint name.

```sh
NOCTIUM_LOCALNET_RPC=http://127.0.0.1:PORT_OF_YOUR_NODE \
NOCTIUM_NESTED_RECORD_MAP_BUNDLES=PATH_TO_BUNDLES \
NOCTIUM_NESTED_RECORD_MAP_MANIFESTS=JSON_OF_MANIFEST_DIGESTS \
NOCTIUM_NESTED_RECORD_MAP_PARAMETER_CACHE=PATH_TO_PUBLIC_PARAMETER_CACHE \
  cargo +1.100.0 test --locked --manifest-path runtime/Cargo.toml --lib \
  --features localnet \
  nested_record_map_finalizes_and_preserves_outer_and_inner_siblings -- --ignored --nocapture
```
