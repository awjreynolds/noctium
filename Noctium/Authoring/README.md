# Readable contract syntax

Authoring.lean elaborates the readable form of a contract. The expression families stand here.

| File | Subject |
| --- | --- |
| `../Authoring.lean` | Statements, declarations and the expressions that no family file holds |
| `Expression/Number.lean` | Numbers and Booleans |
| `Expression/NumberJoin.lean` | Equality, selection and conditionals of numbers |
| `Expression/Bytes.lean` | Byte strings: length, joins, conversions, encoding |
| `Expression/Curves.lean` | Curve points, scalars and signatures |
| `Expression/Hashes.lean` | Hashes and commitments |
| `Expression/Shared.lean` | Helpers that several families use |

Shared names stand in `Noctium.Authoring.Internal`, which only this folder may use.
