# Composition inventory

> Some results on this page are not confirmed for the current target, Ledger 10.1.0.0-rc.2 with ZKIR 4.0.0-rc.2. They were recorded with an earlier compiler build or an earlier Midnight version, or still need a review. The version of a result is known only where the page names it. The [open list](pending-evidence.json) names each one.

The inventory cites 23 theorems whose reader assumptions still need checks against current compiler output. A `proved` label describes a theorem under its premises. It gives no proof for the current emitted contract until those checks pass.

The [inventory](zkir-compositions.json) lists operation, type and control-flow combinations that the compiler admits or refuses. An admitted combination has a proof status for each direction. A refused one has its exact diagnostic and an owning issue, or a reason for having none. Each unproved operation in the [IR](../../Noctium/IR/Effect.lean) inventory has one owner in `openProofs`.

[EffectCallAgree](../../proofs/EffectCallAgree.lean#L264) proves `effect.counterBound` for a successful compilation under its premises. The producer cites a whole-call proof for 42 counter bound rows. The `numbered-insertion` group tracks the missing whole-call proof for `numberedInsert`. The whole-call check covers unsigned less-than in stored expressions and entrypoint returns.

It supports [#97](https://github.com/awjreynolds/noctium/issues/97), [#96](https://github.com/awjreynolds/noctium/issues/96) and [#35](https://github.com/awjreynolds/noctium/issues/35). The set admitted for launch is undecided, so the file records `launchAdmitted` as `undecided` and selects nothing.

## Check and update

```sh
source scripts/noctium-dev-env.sh
python3 scripts/check-compositions.py
python3 scripts/query-capability.py composition effect.writeCell --full
```

The check builds the library modules that the [producer](../../tests/CompositionInventory.lean) imports, then runs it. The run takes about 90 seconds on three threads. It fails on a missing, extra or duplicate row, a changed diagnostic or proof scope, and a changed theorem premise. Add `--emit` to regenerate the file. Each new diagnostic then needs a `kind` and an `issue` or `reason`, which later runs keep.

Owners of unproved combinations are assigned by family. A family names operations by row id or pattern, with one reason and one issue. The check fails when an operation with an unproved admitted combination has no family or two, and when a pattern matches no such operation. It does not check that the reason is right. A family owns every unproved combination of its operations, so the issue is an area owner, not a plan for each combination.

## Read a row

`{T}` in a combination stands for each type in its list. `contexts` names every position with the same outcome.

- `reverse`: a satisfying native assignment implies the source run.
- `forward`: a source run has a native witness.
- `conditional`: the theorem has an open premise that the check does not discharge.
- `unproved`: no cited theorem covers the emitted artifact.

The producer checks program conditions when building the inventory. Those checks leave the reader assumptions above open. The `claims` table lists all premises. Hash agreement, canonical inputs and the ledger run remain assumptions about an execution. The producer runs as compiled Lean. For claims about the lowerer, this includes [three functions without a proof](../development/assurance.md#unproved-functions-in-the-compiled-circuit-check).

The entrypoint and circuit theorems cover artifacts lowered with rewrites off. Default builds remove repeated range checks and assertions. `shippedUnchanged` is true where that gives the same artifact. Where it is false, the `rewrites` row gives the array theorems. For ledger entrypoints with scalar circuits, returns and guards, and effects on cells or plain maps, `checked_bytes_accepted_iff` covers the shipped artifact in both directions: the [unguarded](../../Noctium/Verification/ShippedCertificate.lean) and [guarded](../../Noctium/Verification/ShippedGuardedCertificate.lean) versions apply to bytes that pass their executable checks. Each check refuses a contract with any declaration other than an unaligned scalar cell or a scalar map, or a circuit with a nonscalar input, even where the entrypoint does not use it. Every program that passes therefore has an admitted state and canonical inputs, as `check_applicable` proves. Acceptance is stated for whatever operations the transcript holds, so the compiled Impact plan is not a premise: the published field vector fixes the operations. The circuit also keeps every input within its source type, as `checked_bytes_canonical` proves. The theorems still assume the native hash, the meaning of each ZKIR instruction, and that every operation in the transcript is one that the `NativeState` model encodes and runs as the ledger does. The inventory rows do not yet cite these two. The [optimization readiness record](../development/zkir-optimization-readiness.md) covers each rewrite.

Pure and ledger helper rows cite `checked_circuit` or `checked_entrypoint` where the [helper check](../../Noctium/Verification/HelperCertificate.lean) accepts the compiled output. The check runs the source helper and the lowered circuit or effects on symbolic inputs, and compares their results and ledger state on every path. An accepted output finishes and fails exactly when its source helper does. This theorem stops at the typed IR, so a row is `proved` only when a native theorem also covers that output. The other helper rows are:

- `conditional`: the helper check accepts the output, and no native theorem covers it.
- `unproved`: hosted and portable helpers, and programs that use byte strings, curve or foreign values, opaque values, witnesses, private-state staging, events, claims, or state other than cells and plain maps. A Poseidon hash in a conditional branch is also unproved, because the typed IR evaluates it on both paths.

The check starts from the elaborated helper program. Parsing and elaboration of the readable syntax have no theorem. Two theorems join the check to the default artifact of a ledger helper, in both directions:

- [`HelperShipped.bytes_follow_helper`](../../Noctium/Verification/HelperShipped.lean) covers scalar helpers without branches, including Poseidon, under the ledger assumptions of the shipped-artifact checks above. `scripts/proofs/replay-helper-lowering.sh` replays it on two compiled entrypoints and takes about 30 seconds.
- [`HelperCalls.bytes_follow_helper`](../../proofs/HelperCalls.lean) covers helpers whose entrypoint also passes the whole-call check below, including branches and Map membership. It is the `helper-call` claim. Inventory rows probe it with one operation at a time, in straight code, a branch, a loop and after a conditional return. The replay applies both checks to three larger helpers, `transfer`, `batch` and `settle`. `settle` compares records, and each arm of its branch casts to a smaller type before a write.

[Boolean cases](../../proofs/BooleanCalls.lean) has two entrypoints that state their conditions directly. One condition is a `boolAnd`. The other guards a write whose key and value can both fail. The kernel evaluates their accepted, skipped and refused calls. It cannot unfold the helper compiler, so the replay runs the accepted and refused helper calls as compiled code.

A pure helper has no such theorem for `boolAnd`, because the whole-call check needs a ledger entrypoint.

## State effects

The `effect-call` claim requires the whole-entrypoint reader to accept the default artifact before either direction applies. When [`check`](../../proofs/EffectCallExact.lean) accepts the circuit bytes, `iff_source` proves that the circuit accepts exactly the successful source calls, with the same transcript values, contract state, event log and returned fields. Source means the typed program after elaboration. No general theorem relates it to the text. Besides the check, `iff_source` has three premises:

- The evaluation context uses the Midnight field modulus.
- The `Coordinates` law holds: decoding affine Jubjub coordinates, when it succeeds, returns those coordinates.
- The entering contract state encodes for the declarations.

The direction from source to circuit (`to_accepted`) needs all three. The direction from circuit to source (`to_called`) needs only the encoding, because the statement that the circuit accepts already fixes the modulus. No hash law is assumed.

[`decides`](../../proofs/EffectCallDecides.lean) gives the one outcome for a list of arguments, or shows that there is none. `check_applicable` proves that an accepted contract has an encodable state and canonical arguments. [`check_encodes`](../../proofs/EffectCallExact.lean) has one more premise, the Midnight field modulus. It proves that a state of an accepted contract has an encoding exactly when it is a [`TypedState`](../../proofs/EffectCallTyped.lean): every declared field holds a value of its declared type, and every List holds fewer than 2^64 items. A state with a second field of the same name is not a `TypedState` when a scalar map has the name of a declared tree.

The check covers these effects, alone or in sequence, without a condition or under one that is not the literal `true` or `false`. It refuses an effect or `assert` whose condition is such a literal, or reduces to one through `let`, `disclose`, an inline assertion or a selection between two equal literals. For example, it refuses `when true assert x == y, "mismatch"`, so this theorem does not cover that entrypoint. For scalar cells and plain maps, the older guarded theorem above can still apply. The check refuses the condition `let b = true in b` and accepts `let b = p in b` for an input `p`. It also accepts `boolAnd(true, on)` and `1 == 1`, because the circuit computes them. The limit applies to the whole list:

- Cell reads and writes.
- Map and nested map reads, membership, writes, removal, size and emptiness.
- `absent` on a Map, which the compiler admits only without a condition.
- Set and nested set insertion, membership, removal, size and emptiness.
- Counter reads, resets, increments, decrements, `counterLessThan` and [`raise ... to` and `lower ... to`](../../proofs/EffectCallCompile.lean#L225). An amount is below 2^32, as the ledger instruction requires.
- Map and set operations whose last key is a record: scalar reads, membership, writes and removal.
- Writes of a record to a cell, a map or a nested map.
- Reads that bind every field of a record, from a cell, a map, a nested map or a map with record keys. A stored shielded coin is read in the layout of its cell. The call must not already use the names that the fields get.
- List length, `head`, `pushFront`, `popFront` and reset, in a slot or below map keys. A push fails when the length would leave 64 bits. The head of an empty List is refused. A pop of an empty List leaves it as it is.
- Block time comparisons and `readSelf`, under the separate `effect-call-context` claim below.
- Unsigned comparisons and Bool values built with `boolAnd`, `boolOr` and `boolXor`, including `boolNot`.
- Boolean literal values, `poseidon2` with a domain and two operands, and widening unsigned casts with checked bounds.
- Events whose payload is empty or one Bytes32 value.
- `require`.

Values, keys and record fields are Native, Bool, UInt or Bytes32. No other length of Bytes is covered, because the shared expression rules give only Bytes32 a wire layout. The inventory uses another length only in event payloads. The check refuses any program that uses another effect or type, or declares state with a key, value or field of another type, even when the entrypoint does not use that state or only asks whether a key is present. The operands of a conditional effect may need their own range or Boolean rows. They can use constants, references, `let`, sums, casts, checked subtraction, equality, unsigned order, Boolean gates, selection of scalars and an inline assertion. The check refuses a conditional effect whose operand uses anything else, such as a hash or a curve operation, unless an unconditional part of the source needs the same rows. `memberPath` on a flat Map does not reach the check: the compiler refuses the declaration and names `readMember`. No effect on a `numberedSet` is covered, and the check refuses every entrypoint of a contract that declares one. No effect that receives, claims, sends or mints a coin is covered. 3,468 admitted rows are about a container of coins. 639 rows about stored coins have a proved effect call: coins in a Cell, List or Set, or as the values of a Map. 564 rows with the fields of a coin as a Map key have one too. A contract can write such a key with a plain record, but not with a `Coin`. The other rows about a container of coins have no proof, because an `OpaqueBytes`, Jubjub or foreign curve value is a Map key, or is the value that the call reads or writes. 6 rows of `require` and `emitEvent` have a proved effect call and no coin. The checker counts these four numbers and compares them with this page. Claiming, minting and sending a coin have no proved row in this inventory. Merkle effects are refused because the ledger model has no Merkle tree and no root or rehash instruction. Those rows stay `unproved`.

A contract with one condition under `assert` and again under `when` repeats the comparison in its circuit. [Guard sharing](../../proofs/EffectCallRows.lean) uses only earlier definitions and matches both operands in order, the width and the equality with zero. It shares only when range rows hold both operands to that width. The circuit fixes the result of a comparison without them. The range rows show that the pinned VM does not stop. [`accepted_unshared`](../../proofs/EffectCallExact.lean) proves the same acceptance on the decoded rows before sharing.

The circuit computes the operands of a conditional effect even while the condition is false. The compiler therefore replaces each step that can fail, such as a cast to a smaller type, with one on a safe value. [`EffectCallGate.lean`](../../proofs/EffectCallGate.lean) proves that a replaced operand has the source value while the condition is true, and that its rows accept while the condition is false. This applies to every effect that the check covers.

The pinned VM tests more than the constraint of some rows. The statement that the circuit accepts includes those tests as [`Tested`](../../Noctium/Zkir/Meaning.lean), and the check refuses a row whose tests could stop the VM on a call that the source accepts. [`constraints_suffice_unshared`](../../proofs/EffectCallExact.lean#L472) proves that the constraints of the emitted rows already imply the tests, for a checked circuit whose ledger instructions run. [`accepted_emitted`](../../proofs/EffectCallExact.lean#L484) states acceptance without the tests. The first needs the Midnight field modulus and an entering state that encodes. Given curve and hash functions that match the pinned ones, these are the decoded rows where the VM can stop although the row's constraint holds:

| Row | The VM stops when | The check requires |
| --- | --- | --- |
| `less_than` | An operand is wider than `bits` | A literal in range, or a `constrain_bits` row of that width or less that the source accounts for |
| `assert` | The value is neither zero nor one | A source Boolean, or the result of a comparison or equality test |
| Conditional `public_input` | The guard is neither zero nor one | A source Boolean |
| `constrain_bits` | The width is 255 or more | The decoder allows at most 248 |
| Any row | An operand has another kind or no earlier definition | The decoder tracks kinds and definitions |

[`row_checks.rs`](../../scripts/proofs/native/row_checks.rs) inserts rows of the first three kinds, `less_than`, `assert` and conditional `public_input`, into an accepted private claim and confirms that the pinned VM refuses them. The [rc.2 differential replay](effect-machine.md) exercises the last two rows of the table. The replay below inserts the same three kinds and requires the Lean check to refuse them.

The `effect-call-context` claim covers a call that compares the block time or reads the contract address. `check` refuses such a call, and the weaker `checkIn` accepts it. `iff_source_in` and `decides_in` then prove the same equivalence with one more premise: the machine stack below the contract state holds the block time and the address of the source context, at the positions where `onchain-runtime` puts them. Null stands for a missing value, and a call that reads it is refused. The premise is about the ledger, so these rows are `conditional`. The caller, the token balances and the checkpoint are not covered.

The statement covers the decoded circuit and a Lean model of the ledger instructions that it publishes. The [plan theorem](#plan-file) below covers the Impact plan file. The statement does not cover gas, stack height, storage limits or how the ledger splits the transcript into segments. The model of the instructions is an assumption. The [rc.2 comparison](effect-machine.md) lists the instructions at `e95ea68` and checks [EffectCallMachine.lean](../../proofs/EffectCallMachine.lean) against the VM, including successful logs with no event.

### Plan file

[`accepted_builds`](../../proofs/EffectCallPlan.lean#L524) covers the plan file (`*.impact.json`) of a call that passes `check` and `checkPlan`. [`called_builds`](../../proofs/EffectCallPlan.lean#L537) says the same for every successful source call. [`run_builds`](../../proofs/EffectCallPlan.lean#L547) starts from a successful `Entrypoint.run` with fixed arguments in the declared order. It proves that the next state has an encoding, that the circuit accepts exactly these arguments, and that the plan below belongs to this run. Its premises are the two checks, an entering state with an encoding, and the pinned modulus and curve coordinates. `checkPlan` does two things.

It compares the whole file with [the one plan that the compiler writes](../../proofs/EffectCallPlan.lean#L140) for the call in a build that emits no separate circuit files, as JSON values, so it refuses a plan that names such a file and every plan for a constructor that the compiler refuses to write. This covers every field: the target, the names, the state, the constructor, the circuit, the operations, the reads, the assertions and the returns.

It also reads the parts that have a meaning for a call, and compares them with the decoded circuit. When the circuit accepts, [the theorem](../../proofs/EffectCallPlan.lean#L428) gives this for an evaluation of the plan by the source evaluator, over the values of the source run:

- The declared reads, in order and under their conditions, are the public transcript.
- Each output expression of the plan's circuit has the value of that output.
- The operations are exactly the ledger instructions that the circuit publishes. They run from the entering state to the next state of the source call.
- The returns are the returned fields.
- Each entry of `guards` and of the circuit's `constraints` holds. The unconditional entries of `guards` are the assertions of the source, in order.

The evaluation leaves out private inputs that no part of the plan names. An assertion of an absent key uses the value false. These things are not proved:

- What the state layout, the constructor and the names in the plan mean. They are only equal to what the compiler writes.
- That the form of a conditional entry of `guards` means the source assertion. It is equal to what the compiler writes, and it holds.
- That the Rust host evaluates a plan as this definition says. The host evaluates `constraints` and then `guards` only to find the text of the first failed assertion. It does so when the compiler record has one text for each of them. A false one does not stop the execution of the plan. [A test](../../runtime/src/compiler_record.rs) shows this. The circuit enforces the assertions.

`checkPlan` reads the scalar operations: index, push, read check, membership, insertion, removal, map size and emptiness, counters, List length, pop and reset, and events. It refuses record operands, coins, Merkle trees, context reads, calls to other contracts and hosted inputs.

[The replay](../../scripts/proofs/EffectCallPlanReplay.lean) checks 22 emitted plans, among them Owned `transfer` and `mint`, and requires the refusal of every changed copy. Their number is fixed for each file, 25,588 in all. The copies go through [`checkParsed`](../../proofs/EffectCallPlan.lean#L176), the part of `checkPlan` that follows the parsing. For each field of the file, one copy without it and one copy with another value also go through `checkPlan` as bytes. It also requires the refusal of 9 plans with record operands.

[Four theorems](../../scripts/proofs/OwnedCalls.lean) join this to the [Owned token](../guide/owner.md), for each call one from an accepted circuit and one from a source run. They have the two checks and a [`Sound`](../../examples/Owned/Proof.lean#L218) entering state as premises. The replay runs both checks on the emitted files of `transfer` and `mint`, and both pass.

[Four theorems for the exact files](../../scripts/proofs/OwnedKernel.lean) have neither check as a premise. Lean's kernel evaluates them on the emitted bytes of `mint` and `transfer`, so these theorems do not trust compiled Lean. They cover the circuit, the run of the plan and its unconditional assertions. They do not say that the whole plan file equals what the compiler writes: the kernel cannot evaluate the plan writer and `Json ==`.

**No check of a pull request runs this proof**, so a green pull request says nothing about it. A person starts it on a hosted machine with the suite `call-replays` of the [long checks](../development/long-checks.md), or runs `bash scripts/proofs/replay-effect-calls.sh --kernel`. It adds about one minute and needs 6 GB of memory.

[Twenty-six emitted entrypoints](../../proofs/EffectCalls.lean) instantiate the theorem with accepted and refused calls. A second [producer](../../tests/EffectCallInventory.lean) runs the check on every admitted effect and stored expression row. This replay checks both. No theorem shows that the check accepts everything the compiler emits. The [Owned replay](../../scripts/proofs/OwnedReplay.lean) checks transfer and mint on their exact bytes and exercises a guarded comparison on 24 inputs. Two further entrypoints put a let-bound true on opposite sides of XOR. Only a literal true triggers the NOT lowering. The replay also requires ten altered files to fail. For 33 emitted entrypoints, those twenty-six among them, it also requires the check to refuse each changed copy of the circuit. The [changes](../../scripts/proofs/EffectCallReplay.lean) are one removed row, one replaced entry of a row's `inputs` or `vals`, one removed wire guard, one changed operand of a Boolean row, one changed operand or width of a comparison, two different adjacent Impact rows exchanged, or one inserted row that the VM can refuse. An inserted `transient_hash` row that nothing uses is read and then refused. The removals skip rows that change nothing: range checks on literals, assertions of the constant one, and repeats of an asserted comparison. Operands in other fields are not changed. An inserted row uses an input wider than one bit where the entrypoint has one. `pauseThenAssert` has none, so its inserted rows use only literals:

```sh
bash scripts/proofs/replay-effect-calls.sh
```

`check-compositions.py` alone carries these citations over and says so. To record them after a compiler change, keep the output of the second producer and pass it on. The replay keeps the file even when it finds old rows and fails:

```sh
bash scripts/proofs/replay-effect-calls.sh "$PWD/build/experiments/effect-call-rows.jsonl"
python3 -B scripts/check-compositions.py --emit --effect-calls build/experiments/effect-call-rows.jsonl
```

## Derived and chosen dimensions

The producer reads constructors of expressions, effects, state kinds, ledger values, helper terms, statements, operations and rewrite modes from the Lean environment. A fresh producer run probes new constructors. The inventory includes rows for `counterBound`, `numberedInsert` and `ult`. A new argument type stops elaboration until it has probe values.

These dimensions are chosen by hand:

- Types: every `Ty` constructor and foreign kind, with UInt64, UInt128 and Bytes32 as representatives.
- Lengths, bounds, literals, one plain record and the shielded coin record.
- Type pairs in effects and ledger state: beside Native, or both equal. The producer tests every pair for a Map write and stops if key and value admission interact.
- State paths: root, one key of each type, or two Bytes32 keys.
- Contexts: output, return, plain and guarded store, a plain, guarded or repeated effect, and four helper shapes.
- Compiler passes other than rewrite modes.

## Not covered

- Two different effects in one entrypoint, or paths deeper than two keys. The `effect-call` theorem admits both, but no row probes them.
- Constructor actions, circuit constraints and private circuit inputs.
- Values at size limits.
- Helper terms inside a loop are evaluated and discarded, so pruning can remove their native rows.
