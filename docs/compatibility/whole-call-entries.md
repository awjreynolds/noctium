# Whole-call checks for example entrypoints

The Noctium orchestrator ran [`scripts/proofs/entry-verdicts.sh`](../../scripts/proofs/entry-verdicts.sh)
on macOS arm64 on 29 December 2026, at commit
`399f2a7511b6aaf10a9ba1d949feb0eefbf75dee`. A second worker ran
it at `5198e1145ab1786c31904602eef34ce241aa79db` and reported the same
totals. No changes to `Noctium/`, `proofs/` or the example contracts
between those commits were reported. Their table is the
[orchestrator's record](https://github.com/awjreynolds/noctium/issues/96#issuecomment-8203526843).
On 30 December 2026 a worker ran the script again at commit
`a47338880ad3161c2b3dd3655e0b6a12ecb6fd8a`, with two more example contracts. The 50 earlier rows are
unchanged, and `Lamp.inspect` and `TwoCodeRelease.approve` were added. The
retained table below is that output; its SHA-256, including the final newline, is
`ce81d6fad34e6fafd24d1c0e9b477ca1f045dad2463d49eebbbddf0fe97279ae`.
Dot counted the entries separately from the Lean sources at
`5198e1145ab1786c31904602eef34ce241aa79db`. Dot did not run Lean.

## What a pass means

Here `true` means the compiled Lean program
[`judge`](../../tests/EntryVerdicts.lean) accepted a particular emitted
circuit using `Noctium.EffectCall.check`. The
[`iff_source`](../../proofs/EffectCallExact.lean#L513-L517) theorem relates
accepted circuits to successful calls of the **typed** source, with the
same outcome, under its stated modulus, coordinate and encoding premises.
This is not a proof that the source text means what its author intended,
nor is it an independent audit, a deployment or a proof about every contract.

This table is not a record of 14 kernel runs. Lean's kernel confirms the check
for five of the 14 entries. These proofs are separate from the table:

| Entry | Theorem | Local command |
| --- | --- | --- |
| `EitherKey.stop` | [`checked`](../../proofs/EitherKeyKernel.lean#L14) | `bash scripts/proofs/replay-either-key.sh --kernel` |
| `Mine.mint` | [`mint_checked`](../../scripts/proofs/OwnedKernel.lean#L13) | `bash scripts/proofs/replay-effect-calls.sh --kernel` |
| `Mine.transfer` | [`transfer_checked`](../../scripts/proofs/OwnedKernel.lean#L21) | `bash scripts/proofs/replay-effect-calls.sh --kernel` |
| `TwoCodeRelease.approve` | [`checked`](../../proofs/TwoPersonBlindCircuit.lean#L8) | `bash scripts/proofs/replay-cell-calls.sh --kernel` |
| `Lamp.inspect` | [`checked`](../../proofs/CellLamp.lean#L11) | `python3 scripts/check-unrun-lean.py proofs/CellLamp.lean` |

A pull request runs only the one of `Lamp.inspect`. A person starts the other three on a
hosted machine, with `call-replays` of the [long checks](../development/long-checks.md). For the other nine entries, only the
compiled Lean program gave the answer.

There is a weaker check. [`checkIn`](../../proofs/EffectCallExact.lean#L67-L83)
omits the requirement `grounded call`. Its
[`iff_source_in`](../../proofs/EffectCallExact.lean#L519-L527) theorem needs
the extra premise `Surrounds ctx below` for the query context. This can
cover block-time and contract-address reads; see
[contextual effects](compositions.md#state-effects). The table runs only
the full `check`, not `checkIn`; a `false` here is not a recorded weaker pass.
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
| examples/BoundedScalars.lean | BoundedScalars | apply | false | input has type UInt up to 510, no full bit range | 2 | inputs |
| examples/CellProof/Contract.lean | Lamp | inspect | true |  | 0 |  |
| examples/CheckIn/Contract.lean | CheckIn | arrive | true |  | 0 |  |
| examples/DirectedDisclosure.lean | DirectedDisclosure.Inbox | publish | false | state holds JubjubPoint | 4 | inputs |
| examples/DoubleBooking/Contract.lean | DoubleBooking | bookAlice | false | effect with a literal Bool operand | 1 | unaccounted rows |
| examples/DoubleBooking/Contract.lean | DoubleBooking | bookBob | false | effect with a literal Bool operand | 1 | unaccounted rows |
| examples/EitherKey/Contract.lean | EitherKey | stop | true |  | 0 |  |
| examples/EligibilityEscrow.lean | EligibilityEscrow | release | false | expression poseidon2 | 1 | constraints |
| examples/EligibilityEscrowComposition.lean | EligibilityRegistry | authorize | false | header declares call arguments | 3 | rows: native root input declarations are unsupported |
| examples/EligibilityEscrowComposition.lean | EscrowVault | release | false | effect claimContractCall | 2 | effects |
| examples/NoctiumPrivateClaim.lean | NoctiumExamples.PrivateClaim | claim | false | expression poseidon2 | 2 | constraints |
| examples/Owned/Contract.lean | Mine | mint | true |  | 0 |  |
| examples/Owned/Contract.lean | Mine | transfer | true |  | 0 |  |
| examples/PrivateClaim.lean | PrivateClaim | claim | false | expression poseidon2 | 2 | constraints |
| examples/PrivateStateCounter.lean | NoctiumExamples.PrivateStateCounter | advance | false | expression cast that widens to UInt up to 256, no full bit range | 1 | unaccounted rows |
| examples/ScalarCellTranscript.lean | ScalarCellTranscript | apply | true |  | 0 |  |
| examples/ScalarSerialization.lean | ScalarSerialization.Codec | transcode | false | input has type Bytes 5 | 19 | rows: row outside the constraint model |
| examples/SharedPrice/Contract.lean | SharedPrice | reprice | true |  | 0 |  |
| examples/StandardEvents.lean | StandardEvents.Token | logSpend | true |  | 0 |  |
| examples/StandardEvents.lean | StandardEvents.Token | logCatalog | false | input has type Bytes 512 | 13 | rows: row outside the constraint model |
| examples/StandardEvents.lean | StandardEvents.Token | logHelperSpend | true |  | 0 |  |
| examples/Token/Contract.lean | Token | debit | true |  | 0 |  |
| examples/TwoPersonBlind/Contract.lean | TwoCodeRelease | approve | true |  | 0 |  |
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

52 entries: 14 true, 38 false, 0 of them unexplained.

| Reason | Entries that have it | First detected reason | Sole detected reason |
| --- | --- | --- | --- |
| state is an opaque string | 16 | 15 | 6 |
| expression sliceBytes | 9 | 0 | 0 |
| expression bytesAt | 8 | 0 | 0 |
| input has type JubjubPoint | 8 | 0 | 0 |
| expression cast from Bool to Native | 7 | 0 | 0 |
| expression fromBytes | 6 | 0 | 0 |
| expression concatBytes | 6 | 0 | 0 |
| expression cast from Native to Bool | 6 | 0 | 0 |
| expression bytesLiteral | 5 | 0 | 0 |
| effect with a literal Bool operand | 5 | 2 | 2 |
| input has type Bytes 10 | 4 | 4 | 0 |
| expression transientHash | 4 | 0 | 0 |
| expression poseidon2 | 4 | 3 | 1 |
| expression select of Bytes 1 | 3 | 0 | 0 |
| header declares call arguments | 3 | 3 | 0 |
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
| expression cast that widens to UInt up to 256, no full bit range | 1 | 1 | 1 |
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
| effect | 2 |
| expression | 2 |
