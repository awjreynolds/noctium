# How the compiler works

Noctium compiles a contract written in Lean. For each ledger entrypoint it writes two files for Midnight: a circuit (ZKIR) and a ledger plan (Impact). No proof covers the whole lowering. Instead, a separate check compares the finished circuit with the contract. A theorem says what it means when that check passes.

noctium compile does not run this check. noctium test runs it. A script runs it on the examples of the repository.

![The compiler has eight stages. A contract is elaborated, validated and pruned. One path lowers it to a circuit file, the other to a ledger plan file. Each stage carries the word Proved, Checked after or Tested. A separate check compares the typed contract with the circuit file.](assets/compiler.svg)

- **Proved**: a theorem covers every input in its stated scope.
- **Checked after**: a check with a proved meaning decides for one finished file.
- **Tested**: examples and planted faults only.
- **Assumed**: Noctium gives no evidence of its own.

## The stages

| Stage | Code | Status | What the status leaves out |
| --- | --- | --- | --- |
| 1. Elaborate | [Core elaboration](../Noctium/Frontend/Core/README.md), [Helpers.lean](../Noctium/Helpers.lean) | Tested | Nothing proves that the typed contract says what the text says. |
| 2. Validate | [IR.lean](../Noctium/IR.lean), [Disclosure.lean](../Noctium/Disclosure.lean) | Tested | No general theorem says that an accepted contract leaks nothing. |
| 3. Prune | [Passes.lean](../Noctium/Passes.lean) | Proved | [`pruneEntrypoint_run`](../Noctium/Passes.lean) covers every entrypoint. |
| 4. Lower the effects | [Impact.lean](../Noctium/Backend/Impact.lean) | Tested | Theorems cover the plans of some token calls. None covers every plan. |
| 5. Lower the circuit | [Zkir.lean](../Noctium/Backend/Zkir.lean) | Checked after | Only for the [listed effects](compatibility/compositions.md#state-effects). |
| 6. Remove repeats | [RangeDedup.lean](../Noctium/Backend/RangeDedup.lean) | Proved | [Two theorems](development/zkir-optimization-readiness.md#readiness-by-rewrite) cover circuits whose rows decode as scalar instructions. Curve and byte rows need one more check. |
| 7. Gate and print | [NativeProducer.lean](../Noctium/Backend/NativeProducer.lean), [Accepted.lean](../Noctium/Compile/Accepted.lean) | Tested | No theorem says that the gate refuses every wrong circuit. It runs on the rows and again on the bytes of the file. [`written_circuits`](../Noctium/Compile.lean) says only that each written circuit file passed it, and that no selected circuit is missing. |
| 8. Print | [Compile](../Noctium/Compile), [Compiler.lean](../Noctium/Compiler.lean) | Tested | The [plan check](compatibility/compositions.md#plan-file) compares the plan with the circuit and source call. |
| Rust host | [runtime](../runtime) | Tested | No theorem covers the Rust code. |
| Midnight prover and ledger | Midnight's own code | Assumed | Proof system, hash functions and ledger. |

The whole-call check reads the bytes of one finished circuit file. When that file passes, the theorem holds for it, whatever stages 5, 6 and 7 did. It says nothing about a file that was not checked.

## The main theorem

```lean
theorem iff_source (checked : check decls call circuit = Bool.true)
    (modulus : ctx.modulus = Field.modulus) (law : Coordinates ctx) (hash : Hash)
    (encoded : encodeState decls state = some xs) :
    Accepted circuit ctx hash xs state.events out ↔ Called decls call ctx state out
```

In words: when the check passes, the circuit accepts exactly the calls that the typed contract accepts. Both sides have the same transcript, next state, events and returned values. Take any assignment that satisfies the circuit and whose published ledger instructions also run from the given state. It belongs to a call that the typed contract accepts from that state. So a dishonest prover who chooses other private values gets no other outcome in this model. The theorem does not say that Midnight's proof system is sound.

- [`check`](../proofs/EffectCallExact.lean) is a program that answers yes or no. `circuit` is the bytes of the file.
- [`Accepted`](../proofs/EffectCallExact.lean) is a Lean model of ZKIR and of the ledger instructions. It is not Midnight's code.
- [`Called`](../proofs/EffectCallExact.lean) says that the typed contract succeeds with this outcome.
- `modulus` says that the model uses Midnight's field.
- `law` says that decoding the coordinates of a Jubjub point, when it succeeds, gives back those coordinates.
- `ctx` supplies the hash and curve functions for both the contract and the circuit. For an entry using `poseidon2`, the result describes Midnight’s circuit only if `ctx.poseidon2 d a b` always succeeds with Midnight’s hash of `[d, a, b]`.
- `hash` serves transient hash rows of other lengths. The whole-call check refuses those rows, so this parameter has no effect on checked calls.
- `encoded` says that the state before the call has a ledger encoding.

[`iff_source`](../proofs/EffectCallExact.lean) covers calls without query context reads.

For an entry with a deadline, [`checkAt`](../proofs/EffectCallTime.lean) requires a later use of each time comparison. [`iff_source_at`](../proofs/EffectCallTime.lean) gives the same equivalence for every 64-bit Unix second. The proof puts the same second in the typed call and slot 2 of the ledger query context. We [assume Midnight uses this layout](trust.md#our-models-of-midnight). The caller chooses arguments and proposes a transcript. Ledger replay checks the proposed answer at the block second.

Each proof uses three axioms from Lean: `propext`, `Classical.choice` and `Quot.sound`.

Both theorems leave out the contract text, the plan file, gas, the stack limit, key generation and the constructor. No theorem says that the check accepts everything that the compiler writes.

## Run the check

```sh
bash scripts/proofs/replay-effect-calls.sh
```

The script runs `check` on 31 entrypoints and uses [`checkIn`](../proofs/EffectCallExact.lean) for two more, one reading block time and one reading the contract address. Its theorem [`iff_source_in`](../proofs/EffectCallExact.lean) requires a matching query context. The [example table](compatibility/whole-call-entries.md) runs `checkAt`, which covers deadlines and still refuses address reads.

The script also makes changed copies of each circuit: a row removed, a value replaced, two rows exchanged. The check must refuse every copy. The script also refuses the theorems that it lists if they use an axiom outside the three above. The CI job for it is started by hand.

## Read on

- [What you have to trust](trust.md)
- [The main theorems and their commands](proofs.md)
- [Which operations the check covers](compatibility/compositions.md#state-effects)
