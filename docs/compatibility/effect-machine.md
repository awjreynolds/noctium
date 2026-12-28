# Whole-call instruction evidence for Ledger 10.1.0.0-rc.2

This is evidence, not proof. The [whole-call machine](../../proofs/EffectCallMachine.lean)
describes a subset of the VM. Equivalence on arbitrary decoded programs is false.
The limits below matter when interpreting the event list and the direction from source
acceptance to ledger acceptance.

## Source comparison

I compared `a2b30128ca4b660b73a068e29b56b48ede8c9a74` with
[Ledger e95ea686c5c586be7607af360b24f8e296cf6114](https://github.com/midnightntwrk/midnight-ledger/tree/e95ea686c5c586be7607af360b24f8e296cf6114).
`git diff a2b3012 e95ea68 -- onchain-vm` changes only Cargo.toml.
The VM goes from 4.0.1 to 5.0.0, coin-structure and transient-crypto from 3.0.1 to
4.0.0, storage from 3.0.0 to 4.0.0 and onchain-state from 4.0.1 to 5.0.0.
No instruction encoding or execution arm changed. In onchain-state/src/state.rs
the contract state and operation tags changed and the latest verifier key moved to v4.
The state value field encoding at lines 401–426 did not change. The FAB code in
base-crypto/src/fab and transient-crypto/src/fab.rs, and onchain-runtime/src/context.rs
also have no diff.

Line numbers below refer to [ops.rs](https://github.com/midnightntwrk/midnight-ledger/blob/e95ea686c5c586be7607af360b24f8e296cf6114/onchain-vm/src/ops.rs#L520)
and [vm.rs](https://github.com/midnightntwrk/midnight-ledger/blob/e95ea686c5c586be7607af360b24f8e296cf6114/onchain-vm/src/vm.rs#L425)
under onchain-vm/src. Lines 425–455 check stack depth before execution.

| Fields | ops.rs | vm.rs | Operation and limits |
| --- | --- | --- | --- |
| 01 | 520 | 194–198, 481–485 | lt pops right then left, reads u64s and pushes a strong bit. |
| 02 | 521 | 220–230, 487–491 | eq compares aligned cells. Two serialized cells over 64 bytes cause refusal. One over 64 gives false. Lean compares without a bound. |
| 03 | 522 | 493–512 | type returns a strong byte. Cell, null and map give 0, 1 and 2. Arrays give 3 + 8 times length through 16. |
| 04 | 523 | 513–533 | size returns a strong u64. Lean handles maps only. The VM also accepts arrays and bounded Merkle trees. |
| 05 | 524 | 534–574 | new reads a byte. Lean handles 1 and 2 only. The VM takes the low three bits as kind, permits aliases, and also builds cells, arrays and trees. |
| 09 | 528 | 285–313, 598–645 | log pops a value, decodes a version, kind and data or falls back to version 0 and Misc. Lean appends the raw node. See below. |
| 0b | 530 | 663–666 | pop drops the top value. |
| 0c, 0d | 531–534 | 667–680 | popeq ignores the cached flag. Verify mode requires exact aligned equality and emits no read event (result_mode.rs 44–62). |
| 0e, 0f | 535–542 | 165–192, 681–696 | addi and subi use checked u64 arithmetic with u32 immediates and return strong cells. |
| 10, 11 | 543–546 | 698–718 | push gives weak or strong values. Lean decodes leaves and arrays of leaves only. |
| 12 | 547 | 466–471, 1111–1125 | branch skips unless the cell contains one empty atom. Lean requires one limb. An unfinished skip fails the final state match. |
| 18 | 553 | 755–782 | member pops a key above a map and pushes a strong bit. |
| 19 | 554 | 784–839 | rem preserves container strength. Lean covers uncached maps. |
| 30–3f, 40 | 556–557 | 840–853 | dup copies depth 0–15 including strength. Lean covers only swap depth 0, the adjacent pair. |
| 50–5f, 70–7f | 104–117, 558–575 | 232–276, 855–975 | idx and idxp follow 1–16 literal keys. Missing map keys give null. Missing array positions fail. idxp retains containers and weak keys. |
| 90–9f | 576 | 977–1110 | ins folds up to 15 key and container pairs. Strength is the conjunction of value and container strengths. |

The VM reads numeric atoms from canonical bytes. Lean reads limbs, so a limb count
alone does not establish an atom count. The decoder assumes legitimate field encodings.
It excludes stack keys, cached map operations and Merkle trees. Cache pricing affects
gas. The query stack order and address and time positions are in
onchain-runtime/src/context.rs 859–870 and 981–987.

## A successful log need not produce an event

At vm.rs 38–43, 305–312 and 598–645 the VM bounds the serialized node list twice.
An input over 524,288 bytes gives LogBoundExceeded. If the decoded data exceeds
1,024 bytes, the VM consumes the value and continues without appending an event.
The [event theorem](../../proofs/EffectCallEffects.lean#L1418) uses unconditional
append. Changing the model requires a relation between ledger serialization, source
payloads and [eventNode](../../proofs/EffectCallState.lean#L42). A check on the raw
payload length would measure the wrong object. The largest declared payload is
578 bytes for shieldedReceive ([fields](../../Noctium/IR.lean#L1212)).
The raw VM discrepancy alone shows no failure of a compiled entrypoint.

Gas above the supplied compute or read budget gives OutOfGas (vm.rs 392–412).
The post-step height check rejects more than 65,536 entries (163, 1127–1129).
Neither is part of Lean execution.

## Replay on 28 December 2026

The strict comparison fails. [The Rust driver](../../runtime/examples/effect_machine.rs)
uses seed 197, runs Verify mode on an empty stack with pushes to construct the
entering values, and writes each instruction through the pinned FieldRepr.
[Lean](../../scripts/proofs/CompareEffectMachine.lean) calls decode and step via execute.
Both sides compare refusal or the complete top-first stack, strength flags and ordered
events. Maps compare by sorted entries. The driver reconstructs versioned events
from the VM result. It compares no gas totals, cache trace or error strings.
The VM never returns a partial stack on refusal.

The 20,000 rounds contain 18 programs each, including invalid stacks, nested
map and array updates, random instruction sequences, counter overflow and underflow.
All 360,000 agreed. A version 1 event with 578 nonzero payload bytes also agreed.
The full 360,006 cases took 36 seconds for Rust including incremental compilation and
12 seconds for Lean. The VM accepted 273,221 and refused 86,785.

| Extra probe | Ledger | Lean |
| --- | --- | --- |
| size on an array containing null | Strong u64 1 | Refusal |
| new with byte 0 | Strong empty cell | Refusal |
| branch 0 on a cell with no atoms | Empty stack | Refusal |
| eq on two identical 80-byte cells | TooLongForEqual | Strong true |
| log with 2,048 bytes of event data | Empty stack, no event | Empty stack, one event |

Separate native probes observed OutOfGas at zero budget, StackOverflow on duplicating
the top of a full stack and LogBoundExceeded on a pair of distinct 300,000 and 300,001
byte cells. The FAB serializer limits one atom to 524,287 bytes before VM entry
(base-crypto/src/fab/serialize.rs 20–46). The log bound counts each distinct stored
node's hash and data (storage-core/src/arena.rs 1897–1924).

A repair for arbitrary programs needs more than extra opcode arms. It requires a
canonical cell representation, serialization bounds and event projection. A narrower
alternative needs an explicit operand and resource premise for checked calls, with a
proof for every effect. For example, [fresh](../../proofs/EffectCallEffects.lean#L59)
uses only selected tags, and the empty-map test at line 102 compares counts.
The five counterexamples concern the model as a VM specification. No compiled
source counterexample was established.

## ZKIR 4.0.0-rc.2

[Native](../../runtime/examples/effect_rows.rs) and [Lean](../../scripts/proofs/CompareEffectRows.lean)
agreed on 2,048 seeded cases, with 246 successes and 1,802 refusals.
These exercise the two gaps in the [existing probes](../../scripts/proofs/native/row_checks.rs).
The native preimage checker reads a private u64 and runs constrain_bits on the
field, an undefined wire or a Jubjub scalar. The width is 1–64, 248, 255 or 256.
Lean runs decodeStep and evaluates Holds and Tested for decoded bit constraints.
Wrong kinds, missing wires and excessive widths fail during Lean decoding.
See midnight-zkir commit 57039d9, zkir/src/ir_vm.rs 297–307, 340–360 and 498–500.
Lean caps widths at 248. The VM's excessive-width check starts at 255.
The interval 249–254 lies outside the Lean decoder. No claim covers all ZKIR rows,
preprocessing equivalence for arbitrary files, or proof verification.

Run `bash scripts/proofs/replay-effect-calls.sh` for the R7-a check. The strict VM
comparison reports all five differences and exits unsuccessfully. Do not use this
branch as passing evidence.
