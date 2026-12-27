# Secp cells and map values

All six Secp256k1/Secp256r1 Base, Scalar and Point types support direct scalar cells and scalar map values. [Nested ledger state](foreign-trees.md) describes the same encodings for scalar leaves and typed keys. Record leaves need separate qualification.

```lean
import Noctium.Frontend
open scoped Noctium

noctium_circuit setKey where
  private key : Secp256k1Point
end

noctium_contract KeyRegistry where
  cell storedKey : Secp256k1Point
  entry update uses setKey where
    write storedKey := disclose(key)
    read storedKey as currentKey
    return saved : Secp256k1Point := disclose(currentKey)
  end
end
```

Ledger cells are public. A private witness value needs explicit `disclose` before a write, including a foreign point. Storing a point does not hide its coordinates.

## Representation and defaults

A stored value has the byte widths that Compact uses. Each coordinate, Base or Scalar is a pair of limbs stored in 24 and 8 bytes. A Curve25519 Scalar uses 26 and 7 bytes. A Secp point adds one Field atom for its identity flag:

| Type | Atoms |
| --- | --- |
| Base, Secp Scalar | 24, 8 bytes |
| Curve25519 Scalar | 26, 7 bytes |
| Curve25519 Point | 24, 8, 24, 8 bytes |
| Secp Point | 24, 8, 24, 8 bytes, Field |

The same table, `Kind.fieldWidths` in Lean and `ForeignType::field_widths` in Rust, gives the atoms of Merkle leaves and hash inputs. Transcript inputs and outputs remain one Field per limb. Plan schemas retain the logical source type, so decoding checks the atoms and the canonical native representation.

Default fields are zero and default points are identity. The encoded default point is not all zero. Constructor initialization and inactive guarded reads preserve those logical defaults. A guarded read of an absent map entry returns the default only when its guard is false. An active read still requires a present, valid value.

## Focused evidence

[ForeignStorage.lean](../../tests/ForeignStorage.lean) exercises both families and all roles in six cells and six maps. The [native checker case](../../runtime/tests/foreign_storage.rs) checks constructor defaults, old values, write/read results, overwrite behavior, missing guarded map reads and sibling preservation across two invocations. It also rejects altered public transcript data, a cell of Field atoms, out-of-range limbs and invalid point encoding.

These checks execute the native ledger state machinery and upstream circuit checker. They add no proving keys, proofs or chain deployment. Formal preservation and the remaining storage shapes stay under the [full native goal](../compatibility/GOAL.md).
