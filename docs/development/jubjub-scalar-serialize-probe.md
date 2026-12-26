# Jubjub scalar serialization

Compact 0.38.0 serializes a `JubjubScalar` into 34 bytes: the version bytes `00 00`, then the scalar
as 32 little-endian bytes. The [Compact contract](../../tests/compact/JubjubScalarSerializeProbe.compact)
has one circuit for each direction, and its [program](../../tests/compact/jubjub-scalar-serialize-probe.mjs)
compares these cases:

| Case | Result of Compact 0.38.0 |
| --- | --- |
| 0, 7 and the largest scalar | Decoding gives the same scalar back. |
| The group order plus 7 | Decodes to 7. |
| Another version in the first two bytes | Refused. |

```sh
python3 -B scripts/run-compact-comparisons.py jubjub-scalar-serialize-probe.mjs
```

The [Noctium circuit](../../tests/JubjubScalarSerializeProbe.lean) does both steps for one public
scalar. Its [native test](../../runtime/tests/jubjub_scalar_serialize_probe.rs) covers the scalar 7:
the circuit returns the same bytes and the same scalar, and the checker refuses a changed output. The
other cases of the table are not tested in Noctium. No proof was made and no ledger was called.

Compact 0.36.1 stopped with an internal error on this contract
([#1895](https://github.com/awjreynolds/noctium/issues/1895)).
