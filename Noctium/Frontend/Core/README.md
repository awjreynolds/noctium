# Core contract syntax

Core.lean elaborates the direct form of a contract. The expression families stand here. Their grammar is in `Frontend/Syntax`, their readers are in `Frontend/Surface/`.

| File | Subject |
| --- | --- |
| `../Core.lean` | Entries, state, effects and the expressions that no family file holds |
| `Expression/Number.lean` | Numbers and Booleans |
| `Expression/NumberArithmetic.lean` | Arithmetic and order of numbers |
| `Expression/NumberCast.lean` | Casts between number types and names for numbers |
| `Expression/NumberChoice.lean` | Selection between two values |
| `Expression/NumberJoin.lean` | Equality, and operands that take the type of the other side |
| `Expression/Bytes.lean` | Byte strings: length, joins, conversions, encoding |
| `Expression/BytesWire.lean` | A value as bytes and back |
| `Expression/Curves.lean` | Curve points, scalars and signatures |
| `Expression/Hashes.lean` | Hashes and commitments |
| `CallArguments.lean` | Calls of another contract: the shape of an interface, and arguments as a list or as one record |
| `LongList.lean` | A long list of a contract in parts, and the limit of ledger fields |
| `Expression/Aggregates.lean` | The scalar default. The other aggregate forms exist only in the readable syntax and are refused |
| `Expression/Control.lean` | Names, bindings, assertions and call commitments |
| `Expression/ControlScope.lean` | Values bound to a name for the rest of an expression |
| `Expression/ControlCommitment.lean` | The commitment of a call of another contract |
| `StatementAction.lean` | A statement of an entry as a step of a constructor |
| `Totality.lean` | The operations that cannot fail. A value with any other operation keeps its check |
| `TotalityCases.lean` | Every constructor of an expression, sorted by whether it can fail |
| `RuleCases.lean` | Cases for the rules of the families. Each rule must visit every operand once |
| `Expression/Shared.lean` | Helpers that several families use |

Shared names stand in `Noctium.Frontend.Core.Internal`, which only this folder may use.
