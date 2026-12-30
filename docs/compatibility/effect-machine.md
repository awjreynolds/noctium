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
| 02 | 521 | 220–230, 487–491 | eq compares aligned cells. Two serialized cells over 64 bytes cause refusal. One over 64 gives false. |
| 03 | 522 | 493–512 | type returns a strong byte. Cell, null and map give 0, 1 and 2. Arrays give 3 + 8 times length through 16. |
| 04 | 523 | 513–533 | size returns a strong u64. Both handle maps and arrays. Only the VM handles bounded Merkle trees. |
| 05 | 524 | 534–574 | new reads a byte. The low three bits select cell, null, map or array. The upper five bits give array length. Only the VM builds trees. |
| 09 | 528 | 285–313, 598–645 | log pops a value, decodes a version, kind and data or falls back to version 0 and Misc. Lean tracks emitted versioned records. See below. |
| 0b | 530 | 663–666 | pop drops the top value. |
| 0c, 0d | 531–534 | 667–680 | popeq ignores the cached flag. Verify mode requires exact aligned equality and emits no read event (result_mode.rs 44–62). |
| 0e, 0f | 535–542 | 165–192, 681–696 | addi and subi use checked u64 arithmetic with u32 immediates and return strong cells. |
| 10, 11 | 543–546 | 698–718 | push gives weak or strong values. Lean decodes leaves and arrays of leaves only. |
| 12 | 547 | 466–471, 1111–1125 | branch skips unless the cell contains one empty atom. An unfinished skip fails the final state match. |
| 18 | 553 | 755–782 | member pops a key above a map and pushes a strong bit. |
| 19 | 554 | 784–839 | rem preserves container strength. Lean covers uncached maps. |
| 30–3f, 40 | 556–557 | 840–853 | dup copies depth 0–15 including strength. Lean covers only swap depth 0, the adjacent pair. |
| 50–5f, 70–7f | 104–117, 558–575 | 232–276, 855–975 | idx and idxp follow 1–16 literal keys. Missing map keys give null. Missing array positions fail. idxp retains containers and weak keys. |
| 90–9f | 576 | 977–1110 | ins folds up to 15 key and container pairs. Strength is the conjunction of value and container strengths. |

At base-crypto/src/fab/conversions.rs 36–44 the VM requires one numeric atom.
Lean's `Cell.number` checks the tag count separately from the limbs, treats an
empty atom as zero, requires zero high limbs and checks the low limb against
the destination range. Arithmetic and comparison use u64. Array positions
and new use u8. The decoder covers the alignments Field and Bytes. It refuses Compress and
Option values, which the VM can push and read.
It counts the limbs of a Bytes value and does not bound them, so it also runs 256 as Bytes 1, which
the VM cannot build. A lost range check still fails, because the [theorem](../../proofs/EffectCallExact.lean)
says that every run that the model accepts is a call of the source, whose values fit their types.
It excludes stack keys, cached map operations and Merkle trees. Cache pricing affects
gas. The query stack order and address and time positions are in
onchain-runtime/src/context.rs 859–870 and 981–987.

## Field values in short form

The VM keeps the bytes of a field value. The bytes of p + 5 and of 5 are two values for the VM,
and both are published as the field element 5. The model holds field elements, so it describes
only states and programs whose field values are all in short form, below p.
[`executeWritten`](../../proofs/EffectCallMachine.lean) reads written numbers and refuses each
one that is not below p. The comparison runs it for every case on this page.
`executeWritten_short` proves that it runs every short program as `execute` does, and
`executeWritten_reads` that it runs nothing else.

The proof assumes that the first state holds each Field value in its short form. Our constructor
writes it so. For a contract that another tool deployed, this is assumed, not proved. A later call
adds no long value: push and literal keys refuse one when they are built, and popeq compares bytes
with the stored value. Only the alignment Field has a long form.

The emergency stop needs no such assumption. Its [12 instructions](../../proofs/EitherKeyView.lean)
read the slots 0, 1 and 2 with popeq as Bytes 32, Bytes 32 and Bytes 1, then write slot 2. None is
a branch, eq, member or counter change, and none carries a Field, Compress or Option value. popeq
compares alignment and bytes, so an accepted call shows that these slots hold Bytes. This is an
argument, not a Lean theorem, and it takes the state to be an array of exactly these three slots.

`effect_machine --forms` runs 52 cases with p, p + 5, 0 and 5 as an entering cell or as the
expected value of popeq, alone or between Bytes values, and with other alignments. It prints the number that the bytes spell.
In 40 cases the VM and Lean must agree. In the 12 cases whose label starts with `outside`, the
VM must accept and Lean must refuse.

| Case | Ledger | Lean |
| --- | --- | --- |
| popeq expects p + 5, the cell holds 5, or the reverse, also between Bytes values | ReadMismatch | Refusal |
| addi, subi, lt and new on p or p + 5 | Refusal | Refusal |
| popeq expects p + 5, the cell holds p + 5 | Accepted | Refusal, outside |
| branch 1 on p or p + 5 | Skips | Refusal, outside |
| eq of p + 5 and 5, member of p + 5 in a map with key 5 | False | Refusal, outside |
| push and popeq of a Compress or an Option value | Accepted | Refusal, outside |
| addi 1 on the Compress value 7 | 8 | Refusal, outside |

Compress and Option stay outside because a published Compress value is a hash, from which the
model cannot compute the number or the size that the VM uses. The whole-call check gives no
encoding to a type with these alignments, so it accepts no circuit that publishes them.

## A successful log need not produce an event

At vm.rs 38–43, 305–312 and 598–645 the VM bounds the serialized node list twice.
An input over 524,288 bytes gives LogBoundExceeded. If the decoded data exceeds
1,024 bytes, the VM consumes the value and continues without appending an event.
The [event theorem](../../proofs/EffectCallEffects.lean#L1138) uses
`event_fits` to prove append for every declared event kind and any payload limbs.
[The checker](../../proofs/EffectCallExact.lean) checks the worst case by entrypoint
name before accepting a call. The theorem gains no resource premise.

For a byte atom of declared width n, the serialized maximum is n plus two
flagged integers of width 1, 2 or 3 at the 32 and 4,096 transitions. Actual size
uses the normalized significant bytes in the reversed 31-byte limbs, including
the single-byte encoding for values below 32. A field has a one-byte alignment.
Multiple atoms also encode both list lengths. See base-crypto/src/fab/serialize.rs
20–58, 100–125, 172–200 and 282–362, and transient-crypto/src/fab.rs 486–505.
Two stored hashes and the cell tag add 65 bytes. For a three-cell record,
the array adds 202 bytes and each distinct cell counts once. Two distinct
small header cells add 134 bytes. The VM reads the version as u32 and the
kind as one of 0–10 (vm.rs 278–312). Lean reconstructs the same canonical
header. A bare cell, null or a three-cell array with an invalid header becomes
version 0, Misc (10), with the entire input as data. The 1,024-byte limit then
applies to this entire input. The model excludes other log shapes, including
maps, nested arrays and arbitrary storage graphs.

The largest [declared payload](../../Noctium/IR/Effect.lean) is 578 bytes for
shieldedReceive. Its data takes at most 647 bytes and the record at most 983.
The whole-call fragment emits ledger eq for map emptiness on two eight-byte
counts, at most ten serialized bytes each. `count_fits` proves this bound suffices.
The other equality operation, popeq, has no 64-byte guard. A compiler probe
comparing two private Bytes 128 inputs emitted five ZKIR test_eq rows and an
assert, with no ledger eq. Source equality above 64 bytes therefore need not
trigger a refusal. The declared event kinds offer no oversized payload.

Gas above the supplied compute or read budget gives OutOfGas (vm.rs 392–412).
The post-step height check rejects more than 65,536 entries (163, 1127–1129).
Neither is part of Lean execution.

## Replay on 28 December 2026

[The Rust driver](../../runtime/examples/effect_machine.rs)
uses seed 197, runs Verify mode on an empty stack with pushes to construct the
entering values, and writes each instruction through the pinned FieldRepr.
[Lean](../../scripts/proofs/CompareEffectMachine.lean) calls decode and step via execute.
Both sides compare refusal or the complete top-first stack, strength flags and ordered
events. Maps compare by sorted entries. The driver reconstructs versioned events
from the VM result. It compares no gas totals, cache trace or error strings.
The VM never returns a partial stack on refusal.

The 20,000 rounds contain 18 programs each, including invalid stacks, nested
map and array updates, random instruction sequences, counter overflow and underflow.
All 360,006 agreed, including a version 1 event with 578 nonzero payload bytes
and the five cases below.
The full 360,006 cases took 19 seconds for Rust on a warm build and
12 seconds for Lean. The VM accepted 273,221 and refused 86,785.

| Former disagreement | Ledger | Repaired Lean |
| --- | --- | --- |
| size on an array containing null | Strong u64 1 | Strong u64 1 |
| new with byte 0 | Strong empty cell | Strong empty cell |
| branch 0 on a cell with no atoms | Empty stack | Empty stack |
| eq on two identical 80-byte cells | TooLongForEqual | Refusal |
| log with 2,048 bytes of event data | Empty stack, no event | Empty stack, no event |

Separate native probes observed OutOfGas at zero budget, StackOverflow on duplicating
the top of a full stack and LogBoundExceeded on a pair of distinct 300,000 and 300,001
byte cells. The FAB serializer limits one atom to 524,287 bytes before VM entry
(base-crypto/src/fab/serialize.rs 20–46). The log bound counts each distinct stored
node's hash and data (storage-core/src/arena.rs 1897–1924).

The additional 386 programs agreed on 125 successes and 261 refusals.
The numeric probes generate zero to three atoms, empty atoms, widths up to
63 bytes, leading zeros and values beyond u8 and u64. Each shape reaches
new, addi, subi, lt, idx and ins. Log probes compare complete event contents
for bare cells, null, unknown kinds, invalid versions, noncanonical header
widths and repeated cells. Equal header cells move the fallback payload
cutoff from 619 to 686 nonzero bytes. Other probes cover
size on null and branch 0 on an empty stack (both refuse), new aliases, mixed
equality widths and the adjacent log cutoffs. For nonzero bytes, 60 and 61 give
serialized sizes 64 and 65. Payloads 955 and 956 separate append from omission.
Payloads 523,881 and 523,882 separate omission from refusal. A separate set of
547 generated cells agreed on all three sizes against Rust Serializable and the
sum of hashes and data from serialize_to_node_list. The cases include tuples,
fields, empty and normalized values and both flagged length transitions.

## ZKIR 4.0.0-rc.2

The cases below compare the Lean model with Midnight's calculation of the witness
(`ProofPreimage::check`). They do not read the constraints of the circuit, which are all that
binds a dishonest prover. A row that the calculation refuses and the constraints accept would
not show here.

`Holds` was compared with the constraints for the emergency stop only.
[hostile_wires](../../runtime/examples/hostile_wires/main.rs) puts false values into the pinned
circuits of EitherKey and its control contract, and Lean judges the same values. This covers the
rows of these two circuits. It makes no proof. There is no such result for other row kinds, among them
`and`, `xor`, `neg`, `less_than`, `constrain_eq`, `transient_hash`, `to_bytes` and the curve and
curve scalar rows. For them `Holds` rests on reading the pinned source and on
the cases below. The [proof tests](zkir-overloads.md#proofs) change witnesses for many of these rows and see the
constraints refuse, but they do not run `Holds`.

[Native](../../runtime/examples/effect_rows.rs) and [Lean](../../scripts/proofs/CompareEffectRows.lean)
agreed on 2,214 cases across 25 families, with 325 successes and 1,889
refusals. Each family must include both outcomes. In the assertion and Boolean
families one case fails only that constraint. Rows outside the bit family must
decode before the comparison. The driver retains the
2,048 seeded bit cases and checks 2^248 − 1 and 2^248 on a field wire at
width 248. Undefined wires, wrong kinds and excessive widths fail decoding.
The VM rejects widths starting at 255. Lean caps widths at 248. The range
249–254 lies outside this comparison.
The circuit of `less_than` bounds both operands to max(bits + bits % 2, 4) bits,
so for an odd or a small width it accepts operands that the VM refuses. `Holds`
states the bound of the circuit and `Tested` that of the VM. See
midnight-zkir 57039d9, zkir/src/ir_vm.rs 1357–1367, midnight-zk 4575056,
zk_stdlib/src/lib.rs 844–854, and the [proof tests](zkir-overloads.md#proofs).

The native preimage check runs the raw rows. Lean reads them with
[`resolveRows`](../../Noctium/Zkir/Constraint.lean), which also expands the Boolean
gates, then checks `Holds` and `Tested` for each
step. Distinct input, intermediate, result and claim wires exercise NOT, AND,
OR, XOR, constants, Boolean and field selection, encoding, field arithmetic,
equality, comparisons and assertions. The tests pair a correct result with a
wrong claim using constrain_eq. They also exercise input and output rows,
guarded and unguarded Impact, byte conversion and scalar conversion.
[Existing probes](../../scripts/proofs/native/row_checks.rs) separately insert
invalid comparison, assertion and conditional input rows into a real claim.

Curve cases use the identity point and scalar zero for coordinate conversion,
generator multiplication, multiplication, negation, addition and point equality.
The persistent hash case uses one zero field and its SHA-256 digest.

For three field operands, `transient_hash` reads the domain, left and right in
written order. The destination must equal the canonical field result of
`ctx.poseidon2 domain left right`. A failed oracle call admits no result.
ZKIR 4.0.0-rc.2 (57039d9), `zkir/src/ir_vm.rs:574-582`, collects the operands
as `Vec<Fr>` and stores `IrValue::Native(result)`. Lines 1260-1268 push each
assigned native in order and call `std.poseidon(layouter, &resolved_inputs)`.
The source supplies the first field as a literal. Other arities keep the
general hash interpretation and stay outside whole-call execution.

A literal Boolean supplies a known bit to `cond_select`. Zero selects the
second alternative and one selects the first. See the same file at 432-437
and 1206-1214. The comparison tries both bits with distinct alternatives,
and three hash vectors with correct and incremented claims. The vectors are
[1, 2, 3], [1, p − 1, 3] and [2^64 + 1, 2, 3], where p is the field modulus.
For [1, 2, 3] the VM also refuses the digests of [1, 3, 2] and [2, 1, 3].

These are fixed oracle examples. They check row wiring in the calculation, not the
constraints of the circuit,
general agreement of cryptographic functions, transcript binding, preprocessing
or proof verification. See midnight-zkir 57039d9, zkir/src/ir_vm.rs 297–307,
340–360, 449–470, 498–500 and 619–646.

Run `bash scripts/proofs/replay-effect-calls.sh` for the R7-a check.
