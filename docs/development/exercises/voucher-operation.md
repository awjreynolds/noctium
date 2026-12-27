# A pair: specify and verify a new operation

Exercise name: `voucher-operation`. Read the [session rules](README.md) first.
Two people work together on one copy.

A voucher holds an amount behind a private code. Whoever knows the code may
spend part of the amount. You write the operation, its specification and its
proofs.

## 1. Write the operation

`Voucher.lean` has the inputs, the cells and an entrypoint which only reads.
Complete the circuit and the entrypoint `redeem` so that:

- the private `code` opens the public `tag`: `poseidon2(21, code, 0)` equals `tag`;
- the public `tag` equals the stored `voucherTag`;
- `remaining` falls by the public `amount`, and a call which asks for more than
  `remaining` fails;
- nothing else changes, and the call returns no output.

The code must stay private. The [language page](../../guide/cheat-sheet.md) covers
constraints, guards and unsigned arithmetic.

## 2. Try it

In `VoucherProof.lean`, prove `spends`, `wrong_code`, `wrong_tag` and
`overdraw`. They run your operation on fixed values with a stand-in hash.
Prove the exact error for each rejected redemption. A wrong code gives
`circuit constraint failed`. A valid code for a different tag gives
`state transition guard failed`. Spending more than the balance gives
`unsigned subtraction underflow`.

## 3. Specify it

Replace the five `True` clauses:

| Clause | Must say |
| --- | --- |
| `initial`, `invariant` | The state is a voucher with a canonical tag and a 32-bit balance |
| `precondition` | The request is well-formed. Do not assume that it is honest |
| `enabled` | The code opens the stored tag and the amount is covered |
| `postcondition` | The balance fell by the public amount without going below zero, and the tag is unchanged |

The three `covers_` theorems check that the specification applies to every
well-formed voucher and request. The two `rejects_` theorems check that the
postcondition refuses wrong results.

## 4. Prove it

Prove the remaining theorems. `functional` is the main one. A proof about all
inputs usually goes through one lemma which says exactly when `redeem` succeeds.
See `authorize_iff` in the
[registry proof](../../../proofs/EligibilityRegistryVerification.lean) for the shape.

## 5. Reject a property on purpose

`all_outcomes_refuted` says that a stronger privacy claim is false. The claim is
that failed calls also reveal nothing about the private code. Find two requests
which refute it, and explain in one sentence what an observer learns. Put the
sentence in your record as the `diagnosis`.

## Finish

Run `check`. Copy the two digests it prints into your
[record](README.md#what-to-record). They identify the compiled operation which
your statements describe. No theorem here shows that the circuit agrees with the
source.
