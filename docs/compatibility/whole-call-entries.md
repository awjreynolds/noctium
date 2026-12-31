# Whole-call checks for example entrypoints

On 31 December 2026, [the whole-call check](../../scripts/proofs/entry-verdicts.sh)
ran on macOS arm64 at commit `7605d44eb9bec8bdac2feceaf217aaf5b9df4c3b`.
It accepted 24 of 58 entries. All 34 refusals have a recorded reason.
The SHA-256 of the retained table, including the final newline, is
`6e4e395d60b529e023bb5654985a14c57a49b38ff61cc4462059531d3fc098e6`.

## What a pass means

Here `true` means the compiled Lean program
[`judge`](../../tests/EntryVerdicts.lean) accepted a particular emitted
circuit using `Noctium.EffectCall.checkAt`. The
[`iff_source_at`](../../proofs/EffectCallTime.lean) theorem relates
accepted circuits to successful calls of the **typed** source, with the
same outcome, under its stated modulus, coordinate and encoding premises.
For every 64-bit Unix second, our model puts the block time in query slot 2,
where Midnight's `context.rs` puts it. We [assume this layout matches the
ledger](../trust.md#our-models-of-midnight). Replay checks the caller's proposed
bit against the block second. The time test allows `Escrow.release` before
the deadline and `Escrow.refund` from the deadline onward.
This is not a proof that the source text means what its author intended,
nor is it an independent audit, a deployment or a proof about every contract.

Lean's kernel confirms five of the 24 accepted entries with the original [`check`](../../proofs/EffectCallExact.lean#L81-L83):

| Entry | Theorem | Local command |
| --- | --- | --- |
| `EitherKey.stop` | [`checked`](../../proofs/EitherKeyKernel.lean#L14) | `bash scripts/proofs/replay-either-key.sh --kernel` |
| `Mine.mint` | [`mint_checked`](../../scripts/proofs/OwnedKernel.lean#L13) | `bash scripts/proofs/replay-effect-calls.sh --kernel` |
| `Mine.transfer` | [`transfer_checked`](../../scripts/proofs/OwnedKernel.lean#L21) | `bash scripts/proofs/replay-effect-calls.sh --kernel` |
| `TwoCodeRelease.approve` | [`checked`](../../proofs/TwoPersonBlindCircuit.lean#L11) | `bash scripts/proofs/replay-cell-calls.sh --kernel` |
| `Lamp.inspect` | [`checked`](../../proofs/CellLamp.lean#L11) | `python3 scripts/check-unrun-lean.py proofs/CellLamp.lean` |

Pull requests run the kernel check for `Lamp.inspect`. The hosted
[long checks](../development/long-checks.md) run `EitherKey.stop` in
`stop-proof` and the two Mine operations and `TwoCodeRelease.approve` in
`call-replays`. For the other 19 accepted entries, the verdict comes from
the compiled Lean program.

Contract-address reads still need [`checkIn`](../../proofs/EffectCallExact.lean#L67-L83)
and the extra premise `Surrounds ctx below` of
[`iff_source_in`](../../proofs/EffectCallExact.lean#L519-L527).
The table records only `checkAt`, which requires a later use of each time comparison.
The first detected reason is a diagnostic, not necessarily the first stage
where the check stops.

## Limits not counted as rows

The ledger model leaves out:

- Gas.
- The stack limit.

Neither is assessed by these entry verdicts. See
[what you have to trust](../trust.md#our-models-of-midnight).

A Python consistency test independently inventories example contract entry
declarations from the current Lean source files. It checks each entry's
identity, duplicates and totals, then compares the retained table digest.
An entry of a `noctium_interface` describes another contract. It does not count.
This syntax scan uses the repository's example declaration style; it does
not elaborate Lean or decide whether the recorded verdicts are semantically
correct. A changed verdict is detectable as a changed record, not as an
independently proved false verdict.

## Retained table

| Source | Contract | Entry | Check | First detected reason | Reasons | Check stops at |
| --- | --- | --- | --- | --- | --- | --- |
| examples/AggregateSerialization.lean | AggregateSerialization.Codec | transcode | false | input has type Bytes 10 | 10 | rows: row outside the constraint model |
| examples/AggregateSerialization.lean | AggregateSerialization.Codec | readPayment | false | input has type Bytes 10 | 5 | rows: row outside the constraint model |
| examples/AggregateSerialization.lean | AggregateSerialization.Codec | inspectPayment | false | input has type Bytes 10 | 8 | rows: row outside the constraint model |
| examples/AggregateSerialization.lean | AggregateSerialization.Codec | authorize | false | input has type Bytes 10 | 6 | rows: row outside the constraint model |
| examples/AggregateSerialization.lean | AggregateSerialization.Codec | reviewPayment | false | header declares call arguments | 3 | rows: native root input declarations are unsupported |
| examples/AggregateSerialization.lean | AggregateSerialization.Codec | choose | false | input has type Bytes 6 | 5 | rows: row outside the constraint model |
| examples/AggregateSerialization.lean | AggregateSerialization.PaymentCaller | claim | false | input has type UInt up to 300, no full bit range | 7 | inputs |
| examples/AggregateSerialization.lean | AggregateSerialization.HostedCodec | decode | false | input has type Bytes 36 | 8 | rows: row outside the constraint model |
| examples/Ballot/Contract.lean | Ballot | vote | false | expression concatBytes | 3 | effects |
| examples/Ballot/Contract.lean | Ballot | tally | false | expression concatBytes | 3 | effects |
| examples/BoundedScalars.lean | BoundedScalars | apply | false | input has type UInt up to 510, no full bit range | 2 | inputs |
| examples/CellProof/Contract.lean | Lamp | inspect | true |  | 0 |  |
| examples/CheckIn/Contract.lean | CheckIn | arrive | true |  | 0 |  |
| examples/DirectedDisclosure.lean | DirectedDisclosure.Inbox | publish | false | state holds JubjubPoint | 4 | inputs |
| examples/DoubleBooking/Contract.lean | DoubleBooking | bookAlice | true |  | 0 |  |
| examples/DoubleBooking/Contract.lean | DoubleBooking | bookBob | true |  | 0 |  |
| examples/EitherKey/Contract.lean | EitherKey | stop | true |  | 0 |  |
| examples/EligibilityEscrow.lean | EligibilityEscrow | release | true |  | 0 |  |
| examples/EligibilityEscrowComposition.lean | EligibilityRegistry | authorize | false | header declares call arguments | 1 | rows: native root input declarations are unsupported |
| examples/EligibilityEscrowComposition.lean | EscrowVault | release | false | effect claimContractCall | 2 | effects |
| examples/Escrow/Contract.lean | Escrow | release | true |  | 0 |  |
| examples/Escrow/Contract.lean | Escrow | refund | true |  | 0 |  |
| examples/NoctiumPrivateClaim.lean | NoctiumExamples.PrivateClaim | claim | true |  | 0 |  |
| examples/Owned/Contract.lean | Mine | mint | true |  | 0 |  |
| examples/Owned/Contract.lean | Mine | transfer | true |  | 0 |  |
| examples/PrivateClaim.lean | PrivateClaim | claim | true |  | 0 |  |
| examples/PrivateStateCounter.lean | NoctiumExamples.PrivateStateCounter | advance | true |  | 0 |  |
| examples/ScalarCellTranscript.lean | ScalarCellTranscript | apply | true |  | 0 |  |
| examples/ScalarSerialization.lean | ScalarSerialization.Codec | transcode | false | input has type Bytes 5 | 19 | rows: row outside the constraint model |
| examples/SharedPrice/Contract.lean | SharedPrice | reprice | true |  | 0 |  |
| examples/StandardEvents.lean | StandardEvents.Token | logSpend | true |  | 0 |  |
| examples/StandardEvents.lean | StandardEvents.Token | logCatalog | false | input has type Bytes 512 | 13 | rows: row outside the constraint model |
| examples/StandardEvents.lean | StandardEvents.Token | logHelperSpend | true |  | 0 |  |
| examples/Token/Contract.lean | Token | debit | true |  | 0 |  |
| examples/TwoPersonBlind/Contract.lean | TwoCodeRelease | approve | true |  | 0 |  |
| examples/Vault/Contract.lean | Vault | deposit | true |  | 0 |  |
| examples/Vault/Contract.lean | Vault | withdraw | true |  | 0 |  |
| examples/midnight/Counter.lean | Counter | increment | true |  | 0 |  |
| examples/openzeppelin/ConfidentialToken.lean | OpenZeppelinPort.ConfidentialToken | registerWithKey | false | state is an opaque string | 2 | inputs |
| examples/openzeppelin/ConfidentialToken.lean | OpenZeppelinPort.ConfidentialToken | mint | false | header declares call arguments | 3 | rows: native root input declarations are unsupported |
| examples/openzeppelin/ConfidentialToken.lean | OpenZeppelinPort.ConfidentialToken | sweep | false | state is an opaque string | 1 | state or input encoding |
| examples/openzeppelin/ConfidentialToken.lean | OpenZeppelinPort.ConfidentialToken | transfer | false | state is an opaque string | 2 | inputs |
| examples/openzeppelin/ConfidentialToken.lean | OpenZeppelinPort.ConfidentialToken | _move | false | state is an opaque string | 2 | inputs |
| examples/openzeppelin/ConfidentialToken.lean | OpenZeppelinPort.ConfidentialToken | burn | false | state is an opaque string | 1 | state or input encoding |
| examples/openzeppelin/ConfidentialToken.lean | OpenZeppelinPort.ConfidentialToken | clearMemos | false | state is an opaque string | 1 | state or input encoding |
| examples/openzeppelin/ConfidentialToken.lean | OpenZeppelinPort.ConfidentialToken | totalSupply | false | state is an opaque string | 1 | state or input encoding |
| examples/openzeppelin/ConfidentialToken.lean | OpenZeppelinPort.ConfidentialToken | isRegistered | false | state is an opaque string | 1 | state or input encoding |
| examples/openzeppelin/ConfidentialToken.lean | OpenZeppelinPort.ConfidentialToken | balanceOf | false | state is an opaque string | 2 | unaccounted rows |
| examples/openzeppelin/ConfidentialToken.lean | OpenZeppelinPort.ConfidentialToken | pendingOf | false | state is an opaque string | 2 | unaccounted rows |
| examples/openzeppelin/ConfidentialToken.lean | OpenZeppelinPort.ConfidentialToken | computeAccountId | false | state is an opaque string | 1 | state or input encoding |
| examples/openzeppelin/ConfidentialToken.lean | OpenZeppelinPort.ConfidentialToken | approve | false | state is an opaque string | 2 | inputs |
| examples/openzeppelin/ConfidentialToken.lean | OpenZeppelinPort.ConfidentialToken | allowance | false | state is an opaque string | 2 | unaccounted rows |
| examples/openzeppelin/ConfidentialToken.lean | OpenZeppelinPort.ConfidentialToken | transferFrom | false | state is an opaque string | 2 | inputs |
| examples/openzeppelin/ConfidentialToken.lean | OpenZeppelinPort.ConfidentialToken | burnFrom | false | state is an opaque string | 2 | inputs |
| examples/openzeppelin/ConfidentialTokenComposition.lean | OpenZeppelinPort.TokenMinter | claimMint | false | effect claimContractCall | 2 | effects |
| examples/openzeppelin/PublicSupply.lean | OpenZeppelinPort.PublicSupply | addSupply | true |  | 0 |  |
| examples/openzeppelin/PublicSupply.lean | OpenZeppelinPort.PublicSupply | subSupply | true |  | 0 |  |
| examples/openzeppelin/ShieldedRoleGate.lean | OpenZeppelinPort.ShieldedRoleGate.ShieldedRoleGate | protectedAction | false | state is a Merkle tree | 9 | rows: expected a 32-byte hash atom |

58 entries: 24 true, 34 false, 0 of them unexplained.

| Reason | Entries that have it | First detected reason | Sole detected reason |
| --- | --- | --- | --- |
| state is an opaque string | 16 | 15 | 6 |
| expression sliceBytes | 11 | 0 | 0 |
| expression bytesAt | 8 | 0 | 0 |
| expression concatBytes | 8 | 2 | 0 |
| input has type JubjubPoint | 8 | 0 | 0 |
| expression cast from Bool to Native | 7 | 0 | 0 |
| expression bytesLiteral | 7 | 0 | 0 |
| expression fromBytes | 6 | 0 | 0 |
| expression cast from Native to Bool | 6 | 0 | 0 |
| input has type Bytes 10 | 4 | 4 | 0 |
| expression transientHash | 4 | 0 | 0 |
| expression select of Bytes 1 | 3 | 0 | 0 |
| header declares call arguments | 3 | 3 | 1 |
| effect claimContractCall | 3 | 2 | 0 |
| expression bytesField of Bytes 2 | 3 | 0 | 0 |
| return has type JubjubPoint | 3 | 0 | 0 |
| input has type Bytes 36 | 2 | 1 | 0 |
| expression fromBytes32 | 2 | 0 | 0 |
| return has type Bytes 36 | 2 | 0 | 0 |
| return has type Bytes 10 | 1 | 0 | 0 |
| return has type Bytes 2 | 1 | 0 | 0 |
| input has type Bytes 6 | 1 | 1 | 0 |
| input has type UInt up to 300, no full bit range | 1 | 1 | 0 |
| input has type Bytes 2 | 1 | 0 | 0 |
| input has type UInt up to 510, no full bit range | 1 | 1 | 0 |
| read has type UInt up to 510, no full bit range | 1 | 0 | 0 |
| state holds JubjubPoint | 1 | 1 | 0 |
| input has type JubjubScalar | 1 | 0 | 0 |
| read has type JubjubPoint | 1 | 0 | 0 |
| input has type Bytes 5 | 1 | 1 | 0 |
| input has type Bytes 34 | 1 | 0 | 0 |
| expression eq of foreign Noctium.Foreign.Kind.scalar (Noctium.Foreign.Curve.secp256k1) | 1 | 0 | 0 |
| expression foreignFromBytes | 1 | 0 | 0 |
| expression foreignToBytes | 1 | 0 | 0 |
| return has type Bytes 5 | 1 | 0 | 0 |
| return has type Bytes 6 | 1 | 0 | 0 |
| return has type Bytes 34 | 1 | 0 | 0 |
| return has type Bytes 7 | 1 | 0 | 0 |
| input has type Bytes 512 | 1 | 1 | 0 |
| input has type Bytes 256 | 1 | 0 | 0 |
| effect with 578 payload bytes: emitEvent | 1 | 0 | 0 |
| effect with 81 payload bytes: emitEvent | 1 | 0 | 0 |
| effect with 49 payload bytes: emitEvent | 1 | 0 | 0 |
| effect with 145 payload bytes: emitEvent | 1 | 0 | 0 |
| effect with 80 payload bytes: emitEvent | 1 | 0 | 0 |
| effect with 113 payload bytes: emitEvent | 1 | 0 | 0 |
| effect with 288 payload bytes: emitEvent | 1 | 0 | 0 |
| state is a Merkle tree | 1 | 1 | 0 |
| expression sha256 | 1 | 0 | 0 |
| effect merkleTreeCheckRoot | 1 | 0 | 0 |

| Kind of form | Entries with detected reasons of this kind only |
| --- | --- |
| state | 6 |
| expression | 2 |
| header | 1 |
