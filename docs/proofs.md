# The main theorems

Five theorems carry most of what these pages claim. Each entry gives the statement from the source, its scope, its assumptions and the command that checks it again. [What you have to trust](trust.md) applies to all five.

Each uses only the axioms `propext`, `Classical.choice` and `Quot.sound`. The commands refuse any other axiom.

## 1. The circuit of a checked call

[`iff_source`](../proofs/EffectCallExact.lean)

```lean
theorem iff_source (checked : check decls call circuit = Bool.true)
    (modulus : ctx.modulus = Field.modulus) (law : Coordinates ctx) (hash : Hash)
    (encoded : encodeState decls state = some xs) :
    Accepted circuit ctx hash xs state.events out ↔ Called decls call ctx state out
```

**Says**: the circuit accepts exactly the calls that the typed contract accepts, with the same outcome.

**Scope**: every entrypoint and every circuit file that pass [`check`](../proofs/EffectCallExact.lean). The [composition page](compatibility/compositions.md#state-effects) lists the operations that can pass.

**Assumes**: Midnight's field, one law about Jubjub coordinates, and a state that has a ledger encoding. [Terms](compiler.md#the-main-theorem)

**Leaves out**: gas and the stack limit of the ledger. The [ledger model](trust.md#our-models-of-midnight) has neither.

```sh
bash scripts/proofs/replay-effect-calls.sh
```

## 2. From a helper function to the circuit

[`bytes_follow_helper`](../proofs/HelperCalls.lean)

```lean
theorem bytes_follow_helper
    (lowered : inspect program entryName built depth budget = .ok left)
    (checked : check decls built circuit = _root_.Bool.true)
    (modulus : ctx.modulus = Field.modulus) (law : Coordinates ctx) (hash : Hash)
    (encoded : encodeState decls state = some xs)
    (offered : offers built.circuit.inputs env = _root_.Bool.true) :
    (∃ streams, Passes built env streams ∧
        Accepted circuit ctx hash xs state.events ⟨streams, ys, events, returned⟩) ↔
      ∃ value next,
        HelperSource.run program entryName ctx.poseidon2 env state = .ok (value, next) ∧
        encodeState decls next = some ys ∧ events = next.events.map eventNode ∧
        returned = (named (shape built.returns) value.leaves).flatMap
          fun r => valueFields r.2
```

**Says**: the circuit accepts exactly the finished runs of the helper that the author wrote. When the helper fails, the circuit accepts nothing.

**Scope**: a helper that passes [`inspect`](../Noctium/Verification/HelperCertificate.lean), and whose entrypoint also passes the check above. It starts from the helper after Lean has read it, not from the text.

**Assumes**: the same as the theorem above, and arguments that fit the inputs.

```sh
bash scripts/proofs/replay-effect-calls.sh
```

## 3. The circuit and the ledger plan of a token call

[`iff_source`](../proofs/ConfidentialTokenNativeExact.lean)

```lean
theorem iff_source (checked : check call circuit impact = Bool.true)
    (modulus : ctx.modulus = Field.modulus) (law : Coordinates ctx) (hash : Hash)
    (encoded : encodeState state = some xs) :
    Accepted call circuit impact ctx hash xs streams prior returned last ↔
      Called call ctx state streams prior returned last
```

**Says**: the circuit and the plan file together accept exactly the calls of the typed contract. The first theorem says nothing about the plan file.

**Scope**: calls of the confidential token that pass their own [`check`](../proofs/ConfidentialTokenNativeExact.lean).

**Assumes**: the same as the first theorem.

```sh
bash scripts/proofs/replay-confidential-token-transfer.sh
```

## 4. Contracts with scalar state

[`checked_bytes_accepted_iff`](../Noctium/Verification/ShippedCertificate.lean)

```lean
theorem checked_bytes_accepted_iff
    (accepted : check state sourceEntry bytes = _root_.Bool.true) :
    ∃ call, decodeScalarCallBytes bytes = .ok call ∧
      ∀ (ctx : EvalContext) (hash : Hash), HashAgreement ctx hash →
        ∀ (values : EvalEnv) (inputs : NativeRelation.Assignment) (initial : LedgerState)
          (slots nextSlots : List Slot) (returned : List Scalar),
          CanonicalInputs sourceEntry.circuit values inputs →
          GenericStateEncoding.AdmittedState state initial slots →
          (Accepted sourceEntry call hash values slots nextSlots returned ↔
            ∃ result next, sourceEntry.run ctx values initial = .ok (result, next) ∧
              GenericStateEncoding.encodeState state next = some nextSlots ∧
              returned = returnedValues sourceEntry result)
```

**Says**: the circuit accepts a call exactly when the typed contract succeeds. Both sides have the same next state and the same returned values. Unlike the first theorem, it does not compare events or the transcript.

**Scope**: entrypoints and circuit files that pass this theorem's own [`check`](../Noctium/Verification/ShippedCertificate.lean). It accepts only contracts that hold numbers and Booleans in plain cells and maps, with at most 15 ledger fields.

**Assumes**:

- [`CanonicalInputs`](../Noctium/Verification/ScalarCircuit.lean): every input is present once, in its normal form.
- [`AdmittedState`](../Noctium/Verification/GenericStateEncoding.lean): the state fits the declarations, and the call starts with no events, mints or coin claims.
- [`HashAgreement`](../Noctium/Verification/NativeRelation.lean): the field is Midnight's, and the contract's Poseidon hash always succeeds with the value that the circuit uses.

```sh
bash scripts/proofs/replay-shipped-operations.sh
lake build Noctium.Verification.ShippedCertificate
lake env lean tests/PublishedTheorems.lean
```

## 5. Pruning

[`pruneEntrypoint_run`](../Noctium/Passes.lean)

```lean
theorem pruneEntrypoint_run (ctx : EvalContext) (env : EvalEnv)
    (state : LedgerState) (entry : Entrypoint) :
    (pruneEntrypoint entry).run ctx env state = entry.run ctx env state
```

**Says**: removing constraints that are the literal `true` changes no result.

**Scope**: every entrypoint, every input and every state.

**Assumes**: nothing.

```sh
lake build Noctium.Verification.ShippedCertificate
lake env lean tests/PublishedTheorems.lean
```

## What each theorem assumes

A program writes this table from [the list of published theorems](review/published-statements.json), with every premise that Lean finds. Besides the five above, the list has three from [the compiler page](compiler.md). [What you have to trust](trust.md) explains both rows.

| What you trust | Published theorems that assume it |
| --- | --- |
| Lean's kernel | `Noctium.Compile.written_circuits`, `Noctium.EffectCall.iff_source`, `Noctium.EffectCall.iff_source_at`, `Noctium.EffectCall.iff_source_in`, `Noctium.HelperCalls.bytes_follow_helper`, `Noctium.Passes.pruneEntrypoint_run`, `Noctium.Verification.ShippedCertificate.checked_bytes_accepted_iff`, `OpenZeppelinPort.ConfidentialTokenNative.iff_source` |
| Hash and curve functions | `Noctium.EffectCall.iff_source`, `Noctium.EffectCall.iff_source_at`, `Noctium.EffectCall.iff_source_in`, `Noctium.HelperCalls.bytes_follow_helper`, `Noctium.Verification.ShippedCertificate.checked_bytes_accepted_iff`, `OpenZeppelinPort.ConfidentialTokenNative.iff_source` |

The list has one fingerprint for each theorem. It covers the statement and every definition below it. `python3 scripts/proofs/published-statements.py` compares the list and the table with Lean. It names a changed theorem and the changed files below it. With `--write` it writes both again. No check of a pull request on GitHub does this. A person can [start it there](development/long-checks.md). A pull request is refused in seconds when a file below the theorems changed after the last `--write`, by [one digest of these files](review/published-sources.txt).

## Before you run a command

Run `lake build` first. The scripts compile the proofs that they need and the contracts that they test. `lake build` alone does not check the files in [proofs](../proofs/README.md). The CI jobs for these commands are started by hand.

## Proofs about your own contract

These five theorems connect a contract to its files. They do not say that a contract does what you want. For that you write your own rule. The guide shows [a first proof](guide/proof.md).
