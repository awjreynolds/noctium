# Readable contract syntax

Authoring.lean elaborates the readable form of a contract. The expression families stand here.

| File | Subject |
| --- | --- |
| `../Authoring.lean` | Statements, declarations and the expressions that no family file holds |
| `ScanCases.lean` | Check shape and witness scans against stored children |
| `Expression/Number.lean` | Numbers and Booleans |
| `Expression/NumberJoin.lean` | Equality, selection and conditionals of numbers |
| `Expression/Bytes.lean` | Byte strings: length, joins, conversions, encoding |
| `Expression/Curves.lean` | Curve points, scalars and signatures |
| `Expression/Hashes.lean` | Hashes and commitments |
| `Expression/Aggregates.lean`, `Expression/AggregatesParts.lean` | Records, enums, fields and their encoding |
| `Expression/AggregatesOption.lean` | Maybe, Either and defaults |
| `Expression/AggregatesSequence.lean` | Tuples, vectors, elements and slices |
| `Expression/Control.lean` | Names, bindings, blocks and assertions |
| `Expression/ControlCall.lean`, `Expression/ControlUses.lean`, `Expression/ControlIteration.lean` | Calls, the names that a body uses, map and fold |
| `ScanCases.lean` | Cases for the scans over the tree of an expression |
| `Expression/Shared.lean` | Helpers that several families use |

Shared names stand in `Noctium.Authoring.Internal`, which only this folder may use.
