# The typed contract

What a contract is made of, and what makes it valid. `../IR.lean` holds `Contract.validate`, the check of the whole contract. A part imports only what its line names, or what stands behind it.

| Part | Holds | Imports |
| --- | --- | --- |
| `Expression.lean` | The typed expression `Expr`, visibility, limits of hash inputs | |
| `HashLayout.lean` | Fields, widths and checks of a hashed value | Expression |
| `LedgerValue.lean` | Nested ledger values, paths into them, record and list fields | Expression |
| `Circuit.lean` | Inputs, outputs, call and return views, `Circuit` | Expression |
| `Effect.lean` | Events, claims, `Effect`: one state or token operation | LedgerValue |
| `Contract.lean` | State, constructor, call continuation, `Entrypoint`, `Contract` | Circuit, Effect |
| `ValidationBasis.lean` | `Capabilities`, `Diagnostic`, `TypeEnv`, checks of a type and of unique names | |
| `ExpressionValidation.lean` | `Expr.validate` | HashLayout, ValidationBasis |
| `LedgerValidation.lean` | Checks of a ledger value type and a path key | ExpressionValidation, LedgerValue |
| `ConstructorValidation.lean` | The check of a constructor | Contract, LedgerValidation |
| `CircuitValidation.lean` | `Circuit.validate` | Circuit, ExpressionValidation |
| `EffectValidation.lean` | State lookups and types of one effect | Contract, LedgerValidation |
| `ReturnValidation.lean` | Returns and their packed views | Contract, ExpressionValidation |
| `EntrypointValidation.lean` | Call arguments, guards, order of effects, `Entrypoint.validate` and its theorems | CircuitValidation, EffectValidation, ReturnValidation |

Two parts share helpers under the prefix `Noctium.IR.`: `LedgerValidation` gives `validateStateScalar` and `validateCellOrKeyScalar`, `ConstructorValidation` gives `Constructor.validate`. Other helpers are private.
