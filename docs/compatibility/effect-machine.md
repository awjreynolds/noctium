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
