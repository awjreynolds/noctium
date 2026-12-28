# Core contract syntax

Core.lean elaborates the direct form of a contract. The expression families stand here. Their grammar is in `Frontend/Syntax`, their readers are in `Frontend/Surface/`.

| File | Subject |
| --- | --- |
| `../Core.lean` | Entries, state, effects and the expressions that no family file holds |
| `Expression/Number.lean` | Numbers and Booleans |
| `Expression/Shared.lean` | Helpers that several families use |

Shared names stand in `Noctium.Frontend.Core.Internal`, which only this folder may use.
