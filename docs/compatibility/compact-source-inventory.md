# Pinned Compact source inventory

This audit maps the pinned Compact 0.36.1 source inventory to existing capability
register case IDs. It checks declarations and documented signatures. A mapped row
does not establish semantic parity for every form under that row.

## Sources and method

The source commit is
`7fa3a117c5e7efe9d2c51da04263e5f0b3509144`
(`compactc-v0.36.1`, language 0.28.0). The checker verifies that exact commit
and the blob IDs already pinned in
[the capability register](compact-feature-matrix.json):

| Source | Git blob | Inventory |
| --- | --- | ---: |
| [Grammar](https://github.com/LFDT-Minokawa/compact/blob/7fa3a117c5e7efe9d2c51da04263e5f0b3509144/doc/compact-grammar.mdx) | `39c81b769bcf1cfb6faca488ccfdbc5d0b5c4737` | 65 production headings |
| [Ledger ADT](https://github.com/LFDT-Minokawa/compact/blob/7fa3a117c5e7efe9d2c51da04263e5f0b3509144/doc/ledger-adt.mdx) | `785797a1e757e0937648c7c26b173ae08a037897` | 78 members |
| [Standard-library exports](https://github.com/LFDT-Minokawa/compact/blob/7fa3a117c5e7efe9d2c51da04263e5f0b3509144/doc/api/CompactStandardLibrary/exports.md) | `140bede3714fd1228b8dd65dc3903331fb4ce39c` | 101 headings, 81 circuit or witness signatures |
| [Standard-library source](https://github.com/LFDT-Minokawa/compact/blob/7fa3a117c5e7efe9d2c51da04263e5f0b3509144/compiler/standard-library.compact) | `fb7c33bd830d77b2cf0bb223ca0c92103fcbfbac` | 43 explicit exports |
| [ZKIR v3 library source](https://github.com/LFDT-Minokawa/compact/blob/7fa3a117c5e7efe9d2c51da04263e5f0b3509144/compiler/zkir-v3-library.compact) | `9fcdaffbcc99028d811b7691cd2fd14e9c699aa2` | 7 explicit exports |

The [inventory assignments](compact-source-inventory.json) map every grammar
production to one or more existing register IDs. The checker derives the
`C-ADT-*` and `C-STDLIB-*` IDs from each pinned heading and requires those
rows to exist. The five overloaded exports, `ecAdd`, `ecMul`,
`ecMulGenerator`, `neg`, and `inv`, have 24 separately named signature
assignments in the inventory. All 50 explicit exports in the two compiler
sources have documented headings. Use `--list` for the complete
source-line-to-case mapping.

Twelve ledger ADT headings describe generated host interfaces without a
Compact declaration under the heading. The inventory lists the three
collection iterators, four MerkleTree queries, and five HistoricMerkleTree
queries separately. The generated interfaces retain their ADT register IDs.
The pinned [export reference](https://github.com/LFDT-Minokawa/compact/blob/7fa3a117c5e7efe9d2c51da04263e5f0b3509144/doc/api/CompactStandardLibrary/exports.md#L8-L31)
also states that native types and functions cannot be exported directly at
contract top level. Aliases and wrapper circuits are the documented route.
The checker keeps this unavailable case attached to `C-LANG-MODULE`.

The inventory found no unassigned production, ADT member, export heading,
explicit source export, or documented overload at this pin. It therefore adds
no new delivery issue. Existing `C-*` rows still own their scoped evidence
and work packages under [Compact parity delivery](compact-parity.md).

## Pinned exceptions

| Case | Checked evidence | Retest trigger |
| --- | --- | --- |
| `C-ADT-MAP-INSERT` | [Six-parent booked Map #797](https://github.com/awjreynolds/noctium/issues/797) records a 180-second Compact 0.36.1 timeout. [Upstream #734](https://github.com/LFDT-Minokawa/compact/issues/734) tracks nested Map growth. Five parents remain the compared reference scope. | Pin a compiler with a usable upstream fix, then run the bounded six-parent insertion and overwrite oracle in #797. |
| `C-ADT-LIST-HEAD` | [The retained probe](../../tests/compact/foreign-scalar-list-maybe.mjs) compiles a scalar List push control and reproduces the pinned `cannot-happen` assertion for foreign scalar List head. | Pin a new exact compiler and rerun both sides of that probe. |
| `C-STDLIB-SERIALIZE` | [The retained minimal wrapper](../../tests/compact/JubjubScalarSerializeProbe.compact) reproduces a pinned `check-types/Linlined` internal error for `serialize<JubjubScalar, 32>` and emits no artifacts. The [paired probe](../../tests/compact/jubjub-scalar-serialize-probe.mjs) checks a passing scalar control. [Native codec evidence](../development/jubjub-scalar-serialize-probe.md) records typed Jubjub scalar 7 and its 32-byte wire value. | Pin a newer exact compiler and rerun the minimal wrapper and scalar control before claiming a Jubjub differential match. |

These are checked exceptions, not evidence of equivalent behavior. The inventory
fixture pins their register IDs, retained local evidence and retest triggers.
The related conformance work package is [#35](https://github.com/awjreynolds/noctium/issues/35).

## Reproduce

```sh
git clone --depth 1 --filter=blob:none --branch compactc-v0.36.1 \
  https://github.com/LFDT-Minokawa/compact.git build/experiments/1584-compact-register-inventory/compact
python3 scripts/check-compact-capability-register.py
python3 scripts/check-compact-source-inventory.py \
  --compact-source build/experiments/1584-compact-register-inventory/compact \
  --mutation-checks --list
```

On the audited head, the register validator accepted 221 cases. The inventory
checker accepted 65 grammar productions, 78 ADT members, 101 standard-library
headings, 81 documented signatures, 24 overload assignments, 50 source
exports, and 12 generated interfaces. Its two mutations detected an omitted
overload and rejected a duplicate case assignment. The pinned
`foreign-scalar-list-maybe.mjs` probe reproduced its expected compiler
assertion.
