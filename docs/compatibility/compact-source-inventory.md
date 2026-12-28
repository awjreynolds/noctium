# Pinned Compact source inventory

> Some results on this page are not confirmed for the current target, Ledger 10.1.0.0-rc.2 with ZKIR 4.0.0-rc.2. They were recorded with an earlier compiler build or an earlier Midnight version, or still need a review. The version of a result is known only where the page names it. The [open list](pending-evidence.json) names each one.

This page maps the source of Compact 0.38.0 to the rows of the capability register. It checks
declarations and documented signatures. A mapped row does not say that every form under it gives
the same results in Noctium.

## Sources and method

The source commit is `d542da7d7b9ea109ecf73f44eca43e7bdeedcc56` (`compactc-v0.38.0`, language 0.30.0). The comparison
uses its Ledger 10 mode, so the library source is the one for Ledger 10. The checker verifies that
exact commit and the blob IDs in [the capability register](compact-feature-matrix.json):

| Source | Git blob | Inventory |
| --- | --- | ---: |
| [Grammar](https://github.com/LFDT-Minokawa/compact/blob/d542da7d7b9ea109ecf73f44eca43e7bdeedcc56/doc/compact-grammar.mdx) | `3dbff66e49319c7101fb171e332635e7016042bd` | 65 production headings |
| [Ledger ADT](https://github.com/LFDT-Minokawa/compact/blob/d542da7d7b9ea109ecf73f44eca43e7bdeedcc56/doc/ledger-adt.mdx) | `93a0e392de95e84d496ed47d02cf23e2310844d8` | 96 members |
| [Standard library exports](https://github.com/LFDT-Minokawa/compact/blob/d542da7d7b9ea109ecf73f44eca43e7bdeedcc56/doc/api/CompactStandardLibrary/exports.md) | `e4eeea2eaf7ed4311e7e5b7ff3107fa259cea076` | 106 headings, 82 circuit or witness signatures |
| [Standard library source](https://github.com/LFDT-Minokawa/compact/blob/d542da7d7b9ea109ecf73f44eca43e7bdeedcc56/compiler/ledger-10/standard-library.compact) | `2cda2f27b7a6d574b4baa23a7d41b3bb46fc5317` | 47 explicit exports |

The [inventory assignments](compact-source-inventory.json) map every grammar production to one or
more rows. The checker derives the `C-ADT-*` and `C-STDLIB-*` IDs from each heading and requires
those rows. The five exports that verify other proofs share the row
`C-STDLIB-PROOFVERIFICATION`. The five overloaded exports, `ecAdd`, `ecMul`, `ecMulGenerator`, `neg`
and `inv`, have 24 signature assignments. Signatures under a heading for Ledger 9 are left out. Use
`--list` for the complete mapping from source lines to rows.

Eight names are in the references but not available for Ledger 10. The checker compares them with the
rows that the register marks as removed or not offered.

Thirteen ledger ADT headings describe generated host interfaces without a Compact declaration: the
four collection iterators, four MerkleTree queries and five HistoricMerkleTree queries. The
[export reference](https://github.com/LFDT-Minokawa/compact/blob/d542da7d7b9ea109ecf73f44eca43e7bdeedcc56/doc/api/CompactStandardLibrary/exports.md) also says that native types and
functions cannot be exported directly at the top level of a contract. The checker keeps this case
with `C-LANG-MODULE`.

The other new rows of the register do not come from a heading. They name what the language
reference, the compiler usage and the release notes offer and what no row named before, for example
the order comparison of two values.

## Pinned exceptions

| Case | Checked evidence | Retest trigger |
| --- | --- | --- |
| `C-ADT-LIST-HEAD` | [The retained probe](../../tests/compact/foreign-scalar-list-maybe.mjs) compiles a scalar List push control and reproduces the `cannot-happen` assertion of Compact 0.38.0 for a foreign scalar List head. | Pin a new exact compiler and rerun both sides of that probe. |

These are checked exceptions, not evidence of equivalent behavior. The inventory
fixture pins their register IDs, retained local evidence and retest triggers.
The related conformance work package is [#35](https://github.com/awjreynolds/noctium/issues/35).

## Reproduce

```sh
git clone --depth 1 --filter=blob:none --branch compactc-v0.38.0 \
  https://github.com/LFDT-Minokawa/compact.git build/experiments/compact-source
python3 scripts/check-compact-capability-register.py
python3 scripts/check-compact-source-inventory.py \
  --compact-source build/experiments/compact-source --mutation-checks --list
```

The register has 265 rows. The mutation checks leave out an overload, assign one twice and take the
row of an export away. Each must be refused.
