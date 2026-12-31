# Whole-call checks for example entrypoints

On 31 December 2026, [the whole-call check](../../scripts/proofs/entry-verdicts.sh)
ran on macOS arm64 at commit `e6ebbea73db77345c6865c107513d8a0448f89e8`.
It accepted 24 of 58 entries. Each of the 34 refusals names the line, the statement and what the check does not know.
The SHA-256 of the retained table, including the final newline, is
`85fb494ecdbb17b9b69277098dc5abc1308016e9c8bd0b4212857211245e980b`.

## What a pass means

Here `true` means the compiled Lean program
[`judge`](../../tests/EntryVerdicts.lean) accepted a particular emitted
circuit using `Noctium.EffectCall.checkAt`, and the ledger plan file is
the plan that the compiler writes for that entry. The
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
The table records `checkAt` and the comparison of the plan file. `checkAt` requires a later use of each time comparison.
The first reason comes from [`reasons`](../../proofs/EffectCallReason.lean). It names a limit
of the check or a difference in the files. A refusal does not say that the circuit is wrong.
[Fixtures](../../tests/EntryReasons.lean) change the named thing for each kind of cause and then get a match.
To see the same reasons for your own contract, write `import proofs.EffectCallLine` above it and
`#compare_circuits "folder"` below it, with the folder that `noctium compile` wrote.
[`noctium test`](../guide/testing.md#was-the-circuit-compared-with-the-contract) prints them too.
The [test script](../../tests/compare-circuits.sh) shows this.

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

| Source | Contract | Entry | Check | First reason | Reasons |
| --- | --- | --- | --- | --- | --- |
| examples/AggregateSerialization.lean | AggregateSerialization.Codec | transcode | false | line 22, `frame`: the comparison does not know values of type Bytes 10 | 10 |
| examples/AggregateSerialization.lean | AggregateSerialization.Codec | readPayment | false | line 29, `frame`: the comparison does not know values of type Bytes 10 | 5 |
| examples/AggregateSerialization.lean | AggregateSerialization.Codec | inspectPayment | false | line 34, `frame`: the comparison does not know values of type Bytes 10 | 8 |
| examples/AggregateSerialization.lean | AggregateSerialization.Codec | authorize | false | line 43, `frame`: the comparison does not know values of type Bytes 10 | 6 |
| examples/AggregateSerialization.lean | AggregateSerialization.Codec | reviewPayment | false | line 89, `entry reviewPayment`: the comparison does not know calls with arguments from another contract | 3 |
| examples/AggregateSerialization.lean | AggregateSerialization.Codec | choose | false | line 66, `frame`: the comparison does not know values of type Bytes 6 | 5 |
| examples/AggregateSerialization.lean | AggregateSerialization.PaymentCaller | claim | false | line 116, `amount`: the comparison does not know values of type UIntRange 301, which is no full bit range | 7 |
| examples/AggregateSerialization.lean | AggregateSerialization.HostedCodec | decode | false | line 135, `frame`: the comparison does not know values of type Bytes 36 | 8 |
| examples/Ballot/Contract.lean | Ballot | vote | false | line 75, `assert select(persistentHashVector32(voter, salt, concatByt…`: the comparison does not know concatBytes, as in `concatBytes(sliceBytes(toBytes32(choice)), bytes())` | 3 |
| examples/Ballot/Contract.lean | Ballot | tally | false | line 94, `assert select(persistentHashVector32(left, saltA, concatByt…`: the comparison does not know concatBytes, as in `concatBytes(sliceBytes(toBytes32(choiceA)), bytes())` | 3 |
| examples/BoundedScalars.lean | BoundedScalars | apply | false | line 5, `expected`: the comparison does not know values of type UIntRange 511, which is no full bit range | 2 |
| examples/CellProof/Contract.lean | Lamp | inspect | true |  | 0 |
| examples/CheckIn/Contract.lean | CheckIn | arrive | true |  | 0 |
| examples/DirectedDisclosure.lean | DirectedDisclosure.Inbox | publish | false | line 21, `receiver`: the comparison does not know state of type JubjubPoint | 4 |
| examples/DoubleBooking/Contract.lean | DoubleBooking | bookAlice | true |  | 0 |
| examples/DoubleBooking/Contract.lean | DoubleBooking | bookBob | true |  | 0 |
| examples/EitherKey/Contract.lean | EitherKey | stop | true |  | 0 |
| examples/EligibilityEscrow.lean | EligibilityEscrow | release | true |  | 0 |
| examples/EligibilityEscrowComposition.lean | EligibilityRegistry | authorize | false | line 23, `entry authorize`: the comparison does not know calls with arguments from another contract | 1 |
| examples/EligibilityEscrowComposition.lean | EscrowVault | release | false | line 51, `claimContractCall`: the comparison does not know this statement | 2 |
| examples/Escrow/Contract.lean | Escrow | release | true |  | 0 |
| examples/Escrow/Contract.lean | Escrow | refund | true |  | 0 |
| examples/NoctiumPrivateClaim.lean | NoctiumExamples.PrivateClaim | claim | true |  | 0 |
| examples/Owned/Contract.lean | Mine | mint | true |  | 0 |
| examples/Owned/Contract.lean | Mine | transfer | true |  | 0 |
| examples/PrivateClaim.lean | PrivateClaim | claim | true |  | 0 |
| examples/PrivateStateCounter.lean | NoctiumExamples.PrivateStateCounter | advance | true |  | 0 |
| examples/ScalarCellTranscript.lean | ScalarCellTranscript | apply | true |  | 0 |
| examples/ScalarSerialization.lean | ScalarSerialization.Codec | transcode | false | line 8, `flagFrame`: the comparison does not know values of type Bytes 5 | 19 |
| examples/SharedPrice/Contract.lean | SharedPrice | reprice | true |  | 0 |
| examples/StandardEvents.lean | StandardEvents.Token | logSpend | true |  | 0 |
| examples/StandardEvents.lean | StandardEvents.Token | logCatalog | false | line 35, `ciphertext`: the comparison does not know values of type Bytes 512 | 13 |
| examples/StandardEvents.lean | StandardEvents.Token | logHelperSpend | true |  | 0 |
| examples/Token/Contract.lean | Token | debit | true |  | 0 |
| examples/TwoPersonBlind/Contract.lean | TwoCodeRelease | approve | true |  | 0 |
| examples/Vault/Contract.lean | Vault | deposit | true |  | 0 |
| examples/Vault/Contract.lean | Vault | withdraw | true |  | 0 |
| examples/midnight/Counter.lean | Counter | increment | true |  | 0 |
| examples/openzeppelin/ConfidentialToken.lean | OpenZeppelinPort.ConfidentialToken | registerWithKey | false | line 557, `name`: the comparison does not know an opaque string as state | 2 |
| examples/openzeppelin/ConfidentialToken.lean | OpenZeppelinPort.ConfidentialToken | mint | false | line 579, `entry mint`: the comparison does not know calls with arguments from another contract | 3 |
| examples/openzeppelin/ConfidentialToken.lean | OpenZeppelinPort.ConfidentialToken | sweep | false | line 557, `name`: the comparison does not know an opaque string as state | 1 |
| examples/openzeppelin/ConfidentialToken.lean | OpenZeppelinPort.ConfidentialToken | transfer | false | line 557, `name`: the comparison does not know an opaque string as state | 2 |
| examples/openzeppelin/ConfidentialToken.lean | OpenZeppelinPort.ConfidentialToken | _move | false | line 557, `name`: the comparison does not know an opaque string as state | 2 |
| examples/openzeppelin/ConfidentialToken.lean | OpenZeppelinPort.ConfidentialToken | burn | false | line 557, `name`: the comparison does not know an opaque string as state | 1 |
| examples/openzeppelin/ConfidentialToken.lean | OpenZeppelinPort.ConfidentialToken | clearMemos | false | line 557, `name`: the comparison does not know an opaque string as state | 1 |
| examples/openzeppelin/ConfidentialToken.lean | OpenZeppelinPort.ConfidentialToken | totalSupply | false | line 557, `name`: the comparison does not know an opaque string as state | 1 |
| examples/openzeppelin/ConfidentialToken.lean | OpenZeppelinPort.ConfidentialToken | isRegistered | false | line 557, `name`: the comparison does not know an opaque string as state | 1 |
| examples/openzeppelin/ConfidentialToken.lean | OpenZeppelinPort.ConfidentialToken | balanceOf | false | line 557, `name`: the comparison does not know an opaque string as state | 2 |
| examples/openzeppelin/ConfidentialToken.lean | OpenZeppelinPort.ConfidentialToken | pendingOf | false | line 557, `name`: the comparison does not know an opaque string as state | 2 |
| examples/openzeppelin/ConfidentialToken.lean | OpenZeppelinPort.ConfidentialToken | computeAccountId | false | line 557, `name`: the comparison does not know an opaque string as state | 1 |
| examples/openzeppelin/ConfidentialToken.lean | OpenZeppelinPort.ConfidentialToken | approve | false | line 557, `name`: the comparison does not know an opaque string as state | 2 |
| examples/openzeppelin/ConfidentialToken.lean | OpenZeppelinPort.ConfidentialToken | allowance | false | line 557, `name`: the comparison does not know an opaque string as state | 2 |
| examples/openzeppelin/ConfidentialToken.lean | OpenZeppelinPort.ConfidentialToken | transferFrom | false | line 557, `name`: the comparison does not know an opaque string as state | 2 |
| examples/openzeppelin/ConfidentialToken.lean | OpenZeppelinPort.ConfidentialToken | burnFrom | false | line 557, `name`: the comparison does not know an opaque string as state | 2 |
| examples/openzeppelin/ConfidentialTokenComposition.lean | OpenZeppelinPort.TokenMinter | claimMint | false | line 21, `claimContractCall`: the comparison does not know this statement | 2 |
| examples/openzeppelin/PublicSupply.lean | OpenZeppelinPort.PublicSupply | addSupply | true |  | 0 |
| examples/openzeppelin/PublicSupply.lean | OpenZeppelinPort.PublicSupply | subSupply | true |  | 0 |
| examples/openzeppelin/ShieldedRoleGate.lean | OpenZeppelinPort.ShieldedRoleGate.ShieldedRoleGate | protectedAction | false | line 75, `operatorRoles`: the comparison does not know a Merkle tree as state | 9 |

58 entries: 24 true, 34 false.

| Kind of reason | Entries that have it | First reason | Only reason |
| --- | --- | --- | --- |
| state is an opaque string | 16 | 15 | 6 |
| expression sliceBytes | 11 | 0 | 0 |
| expression byteAt | 8 | 0 | 0 |
| expression concatBytes | 8 | 2 | 0 |
| input has type JubjubPoint | 8 | 0 | 0 |
| expression cast from Bool to Native | 7 | 0 | 0 |
| expression bytes | 7 | 0 | 0 |
| expression fromBytes | 6 | 0 | 0 |
| expression cast from Native to Bool | 6 | 0 | 0 |
| input has type Bytes 10 | 4 | 4 | 0 |
| expression transientHashNativeVector | 4 | 0 | 0 |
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
| input has type UIntRange 301 | 1 | 1 | 0 |
| input has type Bytes 2 | 1 | 0 | 0 |
| input has type UIntRange 511 | 1 | 1 | 0 |
| read has type UIntRange 511 | 1 | 0 | 0 |
| state holds JubjubPoint | 1 | 1 | 0 |
| input has type JubjubScalar | 1 | 0 | 0 |
| read has type JubjubPoint | 1 | 0 | 0 |
| input has type Bytes 5 | 1 | 1 | 0 |
| input has type Bytes 34 | 1 | 0 | 0 |
| expression == of secp256k1 scalar | 1 | 0 | 0 |
| expression foreignFromBytes | 1 | 0 | 0 |
| expression foreignToBytes | 1 | 0 | 0 |
| return has type Bytes 5 | 1 | 0 | 0 |
| return has type Bytes 6 | 1 | 0 | 0 |
| return has type Bytes 34 | 1 | 0 | 0 |
| return has type Bytes 7 | 1 | 0 | 0 |
| input has type Bytes 512 | 1 | 1 | 0 |
| input has type Bytes 256 | 1 | 0 | 0 |
| effect emitEvent with 578 payload bytes | 1 | 0 | 0 |
| effect emitEvent with 81 payload bytes | 1 | 0 | 0 |
| effect emitEvent with 49 payload bytes | 1 | 0 | 0 |
| effect emitEvent with 145 payload bytes | 1 | 0 | 0 |
| effect emitEvent with 80 payload bytes | 1 | 0 | 0 |
| effect emitEvent with 113 payload bytes | 1 | 0 | 0 |
| effect emitEvent with 288 payload bytes | 1 | 0 | 0 |
| state is a Merkle tree | 1 | 1 | 0 |
| expression sha256 | 1 | 0 | 0 |
| effect merkleTreeCheckRoot | 1 | 0 | 0 |
