# Mint scalar processor slice

`proofs/ConfidentialTokenMintProcessorScalar.lean` runs the scalar part of the
pinned mint ZKIR projection. Its memory rejects reads before writes and duplicate
SSA outputs. The interpreter consumes public, private, and active Impact tapes.
It rejects noncanonical booleans, out-of-range `lessThan` operands, failed
assertions, changed or extra active fields, and unsupported cryptographic rows.

The checked layout identifies rows 305 through 316 of the current 317-row mint
program with the twelve supply suffix rows. For canonical 128-bit old supply and
amount, the executable suffix accepts its expected active tape exactly when
their mathematical sum fits in 128 bits. Successful execution emits the same six
public groups as `NativeState.supplyOps`. A separate executable entrypoint runs
the three prefix constraints too, with focused controls for widened old supply,
widened amount, overflow, changed first Impact field, and extra active field.

This is a first processor slice. The Lean interpreter has not been proved
equivalent to pinned Rust `ir_vm.rs`, and the other 302 mint rows, including
cryptographic instructions, do not run in this interpreter. The old committed
377-row fixture is not used for the current 317-row layout claim.

Check locally with:

```sh
lake env lean proofs/ConfidentialTokenMintProcessorScalar.lean
```
