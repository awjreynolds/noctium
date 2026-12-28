# State layout

This page describes how a Noctium contract stores its ledger fields. The form is the one that
Compact 0.38.0 uses for the same field types, so each compiler reads the state that the
other wrote. [Checks](#checks) names the types that a test exchanges.

## Values

The ledger stores an alignment with each value. A Map key includes its alignment. The same
number with another alignment is another key.

| Source type | Stored form |
| --- | --- |
| `Bool` | 1 byte |
| `UInt n`, `UIntRange n` | the bytes that the largest value needs |
| `Counter` | 8 bytes |
| `Bytes n` | n bytes |
| `Native` | Field |
| `JubjubScalar` | Field |
| `JubjubPoint` | two Fields |
| Secp256k1 or Secp256r1 Base or Scalar, Curve25519 Base | 24 and 8 bytes |
| Curve25519 Scalar | 26 and 7 bytes |
| Secp256k1 or Secp256r1 Point | 24, 8, 24 and 8 bytes, and a Field for the identity |
| Curve25519 Point | 24, 8, 24 and 8 bytes |

`UIntRange n` excludes `n`, so `UIntRange 256` takes one byte and `UIntRange 257` takes two.
A record is the sequence of its leaves in declaration order. The rule is the same in Cells,
Map keys and values, Sets, Lists, nested records and constructor state.

## Root

The root of the state is an Array. A field is named by its declaration order.

- Up to 15 fields share one Array.
- Above 15 fields, the root holds segments of 15 fields. The first segment holds the
  remainder. With 16 fields it holds one, and with 30 fields it holds 15.
- Above 225 fields, the segments are grouped in the same way. A contract has at most 3375
  fields. Above about 1100 fields, Lean's recursion limit can stop the compiler. Write
  `set_option maxRecDepth 100000` before the contract.

Each key of a root path is one byte. In a contract with 17 fields, the third field has the
path `[1, 0]`.

A plan file (`*.impact.json`) names a field by its declaration index for every number of
fields. The hosts and the circuit derive the path from it.

A contract that stores `OpaqueBytes` in the format with an extra root entry has at most 14
declared fields.

## Limits of the proofs

The scalar ledger theorems in `Noctium/Verification` cover at most 15 fields. The class
[`FlatRoot`](../../Noctium/Verification/FlatRoot.lean) states this premise. `check` refuses a
larger contract, and
[`stateRefusal`](../../Noctium/Verification/ShippedApplicability.lean) gives the reason. The
compiler, hosts and tests cover nested roots.

## Checks

- `runtime/tests/state_layout.rs` exchanges the states of a contract with 17 fields with
  Compact 0.38.0. The fields cover Bool, three widths of UInt, Native, Bytes32, a Secp256k1
  Base, a Secp256r1 Scalar, a Secp256k1 Point, a Curve25519 Point, a JubjubPoint, a record
  Cell, a record key, a nested Map with a Bool key, a Set, a List and a Counter. Noctium writes
  the same bytes as Compact for the initial state, after writes and after removals, and reads
  back each value that Compact wrote. The circuits accept each call.
- The same file exchanges the states of a contract with 226 Bool, UInt and Bytes32 cells with
  Compact 0.38.0. Its root has three levels. Both write the same bytes for the initial state
  and after a call that writes nine cells: three in the first two segments, three in the middle
  and three in the last segment. Noctium reads back the nine values that Compact wrote.
- The same file runs coin, Merkle tree, Map, List and Counter operations in a root of 14 fields
  and in a root of 26 fields, and compares the results. Compact is not part of this comparison.
- `runtime/tests/state_layout_limits.rs` writes and reads the first and the last field of three
  contracts with 257 fields, a Cell, a Counter and a Map, and of one contract with 3375 fields.
  The circuit accepts each call, the ledger's own machine gives the same state, and no field in
  between changes. A skipped conditional write changes nothing. Compact is not part of this
  test.
- `tests/compact/state-layout.mjs` records the Compact states. Compact reads its own fields from
  the recorded bytes.
- `tests/StateLayoutPaths.lean` compares the root paths with a separate version of Compact's
  grouping rule.
