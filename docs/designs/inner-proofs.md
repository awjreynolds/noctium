# Inner proof checks in Lean

> Some results on this page are not confirmed for the current target, Ledger 10.1.0.0-rc.2 with ZKIR 4.0.0-rc.2. They were recorded with an earlier compiler build or an earlier Midnight version, or still need a review. The version of a result is known only where the page names it. The [open list](../compatibility/pending-evidence.json) names each one.

[The standalone Lean test](../../tests/InnerProofs.lean) defines and exercises
experimental lowering for ZKIR 4.0.0-rc.2 and Ledger 10.1.0.0-rc.2.
The standard compiler and ordinary runtime loader still reject inner proof programs.

The test defines a `redeem` entrypoint. One request binds the field `serial`
to public input `x`. A second request binds the same field to `y`.
`compileBatch` calls `lowerEntrypoint` for the single request and the pair.
The test compares the emitted instructions with the expected order.

Fix the key and its lowercase SHA-256 digest without a hex prefix in the contract build.
Use bare processed KZG MidnightVK bytes. Review the inner circuit and its key provenance.
Lean checks the architecture header and arity. Only a native reader checks the key body.
The key omits field names, meanings and carried accumulator count. Declare zero and
confirm against the issuer's circuit. Never reclassify an accumulator as ordinary fields.

Declare one to three distinct field names in the inner circuit's exact order.
Bind each to a public Native entrypoint input. The example uses `x` and `y`.
Use one or more uniquely named proof witnesses under the same key. Supply Poseidon
proofs in witnessOrder. Names identify slots, not proof bytes. publicStatements lists
the disclosed input names per slot. Proof use is unconditional. A single repeated
proof with the same statement risks linkage through its exposed accumulator.

The effect has no result to copy, store, select or discard. Constructors and guards
have no place in this API. Each proof feeds one preparation. Two or more preparations
feed one accumulation. The final check exposes one accumulator for outer verification.
The test uses `validate` to compare a program with the checked source.

Under inner and outer proof soundness, correct key selection, and completed pairing
checks, acceptance would establish existence of a proof for each ordered statement.
No claim follows about the original proof bytes, issuer intent, freshness or ledger state.
Bind the action and contract domain in the inner relation. For a single-use voucher,
check the public serial against the spent set and insert the serial in the same call.
The compiler does not enforce replay protection.

Run the test from the repository root. The Lean checks use synthetic key headers.

```sh
lake build Noctium.Backend.Zkir Noctium.EntryPointHash
lake env lean --run tests/InnerProofs.lean
```

## Native proof checks

Use `noctium_runtime::inner_proofs::InnerCircuit::load` with the original trusted
entrypoint, an independently pinned SHA-256 digest, and ordered lists of public
Native identifiers such as `%input_publicSerial`. Take these inputs from the reviewed
build. A candidate program supplies no authority over those choices. The reader
checks the processed key body, public arity, entire ordinary program and exact
proof instructions. Rust sees a Native slot for several Lean types, so keep the
source type and disclosure checks in the compiler.

Pass false for the carry flag on Lean artifacts. The Rust-only carried example
uses one extra Accumulator per proof. Its canonical encoding follows the ordinary
fields in the inner instance. The same accumulator joins the result of preparation
before the single final verification. This convention applies only to relations
built with a trailing accumulator. The standard ledger outer proof uses Blake2b
and places accumulator fields first.

Start with a checked base preimage. Supply witnesses in statement order.
`prepare` checks the Poseidon proofs and pairings before proving. `prove` derives
fresh keys, checks the returned public statement against the caller's expected
fields and runs Ledger's verifier, including the deferred pairing. Use trusted
parameters from one setup for all levels. This path does not import serialized
outer keys or install a contract.

From runtime, set MIDNIGHT_PP to the verified parameter directory and
MIDNIGHT_PARAM_SOURCE to file:///unavailable/. Run
`cargo test --locked --offline --test inner_proofs -- --include-ignored --test-threads=1 --nocapture`.
The scalar examples disclose a field through Impact. The small carried example
fixes 123 and the prepared accumulator of a real proof of 123 in a second key.
The test checks the outer accumulator against the independent accumulation of
both pairings. A separate recursive test prepares the child proof inside its
parent circuit. The parent needs k=17. Its ZKIR wrapper needs k=19, so the
recursive test stops after preflight and sizing.
Ledger transaction acceptance, contract state changes and replay still require
local-net tests.
