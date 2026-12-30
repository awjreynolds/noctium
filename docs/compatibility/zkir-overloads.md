# ZKIR overload rows

> Some results on this page are not confirmed for the current target, Ledger 10.1.0.0-rc.2 with ZKIR 4.0.0-rc.2. They were recorded with an earlier compiler build or an earlier Midnight version, or still need a review. The version of a result is known only where the page names it. The [open list](pending-evidence.json) names each one.

Each entry of the [native inventory](zkir-feature-matrix.json) has an `overloads` list with one row for each operand type that the pinned ZKIR 4.0.0-rc.2 source admits in circuit synthesis. Value-type entries hold the row for a circuit input of that type. The list describes coverage and is no plan to cover every row. [#21](https://github.com/awjreynolds/noctium/issues/21) follows one operation.

## Statuses

| Status | Rows | Meaning |
| --- | ---: | --- |
| `tested` | 201 | The compiler emits the overload in the named retained relation. The named test runs that relation on the pinned executor with accepted and rejected inputs. |
| `redundant` | 80 | The compiler does not emit the overload. `replacement` names the operations it uses and `note` gives the reason. |
| `deprecated` | 25 | Upstream has deprecated the operation. `replacement` names the current operations. |
| `missing` | 5 | No source operation reaches the overload. `implementation` lists the source, lowering, validation and test work. The [implementation note](../development/zkir-missing-overloads.md) gives the edits and a recommendation for each. |
| `later` | 13 | The overload belongs to circuits that check other proofs. A contract entry cannot use them yet. These rows are open for [G1](GOAL.md#delivery-goals-and-exit-gates). |

`theorem` records a related Lean theorem, or is null. A name does not show that the theorem covers every occurrence of the row's overload. `lowerCircuit_sound` covers admitted standalone Native circuits under the stated input, hash agreement, lowering, decoding and satisfaction premises. `EffectCall.iff_source` compares a checked circuit with a typed entrypoint under the state encoding, field modulus and coordinate assumptions. The hash is a parameter. The theorem excludes the separate Impact plan file. For persistent hashes, that check admits field atoms and 32-byte atoms only. Neither theorem establishes support for every overload in this inventory.

## Proofs

`proof` names the test that proves a row, or is null. 104 rows have one: 84 `tested`, 8 `redundant`, 7 `deprecated` and all 5 `missing`. They cover every operation that Noctium offers and all three foreign curves. These tests passed with ZKIR 4.0.0-rc.2. They build their own circuits. For the 84 rows they show that the operation proves on ZKIR 4.0.0-rc.2, and nothing about the relation that the compiler emits. Of the other 220 rows, 207 rest on execution and synthesis only. These include curve multiplication on Secp256r1 and Curve25519. The 13 `later` rows have no Noctium source-level test. `runtime/tests/inner_proofs.rs` exercises selected inner-proof and verification circuits directly, but it does not qualify each matrix overload as Noctium-emitted code.

The [proof tests](../../runtime/tests/zkir_constraint_proofs.rs) join rows into 11 circuits from K9 to K14. For each circuit they generate keys, prove an accepted case and verify it. They then check that:

- the verifier refuses the proof after a change to any one public value
- a proof made without the executor verifies for the accepted witness
- the same path fails for a changed public value, and for each row after its witness changes

Two more tests cover the range of a comparison, for 1, 3, 4, 5 and 8 bits. The circuit bounds both operands to an even number of bits, at least four: 4, 4, 4, 6 and 8 here. The executor already stops at the bit count of the row.

- An operand just below the bound of the circuit is proved, also where the executor refuses it. At the bound the pinned prover stops with its own range message, before it reaches the constraints.
- A circuit with only the pinned range constraint on one operand is proved just below the bound. At the bound and above, the lookup of that constraint fails.

The Lean meanings of `less_than` state the bound of the circuit.

The second and third check call the pinned prover directly, so the refusal comes from the circuit constraints. Each altered row changes one witness and keeps the public values. The executor also refuses it.

```sh
NOCTIUM_NATIVE_K14_SRS=/path/to/bls_midnight_2p14 \
  cargo test --manifest-path runtime/Cargo.toml \
  --test zkir_constraint_proofs -- --include-ignored
```

The tests need only the K14 file, whose digest is pinned. They reduce it for smaller circuits, and one test compares the reduced K9 parameters with the official file. Without the parameters, one test still checks that the proved rows match the matrix.

## Check and update

```sh
source scripts/noctium-dev-env.sh
python3 scripts/check-zkir-overloads.py
cargo test --manifest-path runtime/Cargo.toml \
  --test zkir_overloads --test zkir_overload_admission
```

The [script](../../scripts/check-zkir-overloads.py) reads the pinned checkout from the Cargo home and compares its files with the recorded digests. It derives the admitted types from circuit synthesis and fails on a missing or extra row. It infers operand types in every retained compiler relation for the pinned profile. A `tested` row must occur in its relation. An `only-on-zkir-3.2.1` row must occur in its older relation, and the script refuses the status once that relation has the pinned profile. An overload that the compiler emits cannot be `redundant`, `deprecated`, `missing` or `later`. It also checks that each named test and theorem exists.

The [admission test](../../runtime/tests/zkir_overload_admission.rs) derives the same list by execution. It runs every offered operation on the 15 value types that Noctium offers through the pinned executor and circuit synthesis, and the admitted set must equal the rows. It leaves out the `later` rows. Every admitted form returns a known answer and rejects a changed one. This includes the redundant, deprecated and missing rows. The test passed with ZKIR 4.0.0-rc.2.

After a pin or compiler change, correct the rows that the check names. A new `tested` row needs a retained relation and a test that loads it.

## Limits

- `tested` covers off-circuit execution and circuit synthesis. Only a row with `proof` has a generated proof. No row records that a ledger accepted a call.
- An altered proof gives the prover a different input or transcript value. The pinned code still computes every later cell. The tests do not search for other cell assignments, so they do not show that an operation is fully constrained.
- The proved `constrain_bits` row alters the value inside its bound. A refusal of an oversized value by the constraints is not shown.
- The two relations in [`ZkirOverloads`](../../tests/ZkirOverloads.lean) have no generated key.
- Synthesis runs without a witness. For a row without `proof`, a rejected case shows only that the executor refuses it.
- `Bytes<n>` rows use one or two lengths. The script checks that a named test loads the relation, and review decides whether its rejected inputs reach the overload.
- Widths and other immediate parameters are outside the rows. The inventory entry of each operation records them.
- The `later` rows are derived from the pinned source. Direct runtime tests cover selected inner-proof and verification circuits, while each Noctium source-level overload still lacks a test.
- `jubjub_scalar_from_native`, `bytes_into_natives` and `bytes_from_natives` have an upstream retirement note but no replacement.
