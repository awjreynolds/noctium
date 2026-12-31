# Contract language

Import `Noctium.Frontend` and write `open scoped Noctium`. Start with a [circuit and its contract](../contracts/EffectCallCases.lean#L9). The circuit names the inputs. Each entry selects a circuit, reads or changes state and optionally returns values.

| To write | Open |
| --- | --- |
| A circuit, contract, function, interface or migration | [Declarations and statements](language/contracts.md) |
| A number, byte string, curve value, tuple or choice | [Types and bindings](language/types.md) |
| Arithmetic, a condition, an assertion or a disclosure | [Values and conditions](language/expressions.md) |
| An encoding, digest, commitment or signature check | [Bytes, hashes and signatures](language/bytes.md) |
| A cell, collection, record or tree | [State and paths](language/storage.md) |
| Initial state | [Deployment](language/construction.md) |
| A read, update, time check or Merkle operation | [Ledger reads and writes](language/effects.md) |
| A guarded operation | [Conditional ledger actions](language/guards.md) |
| A transfer, claim, checkpoint or event | [Tokens, coins and events](language/assets.md) |
| A callback, private cell, loop or payload | [Witnesses and private state](language/witnesses.md) |

Each example links to the full Lean source. Follow the link for the types, names and enclosing block. Table cells collapse line breaks. A row marked **Refused** describes a spelling the parser recognises to give a diagnostic. Its example shows the correction.

## Whole-call check

The check reads one typed entry and its emitted circuit. [The theorem](../proofs/EffectCallExact.lean) relates successful source calls to acceptance in the Lean model, under [these assumptions](compatibility/compositions.md#state-effects). noctium compile does not run this check. noctium test runs it.

| Label | Scope |
| --- | --- |
| Rule | The check has a rule for this operation or value. The whole entry still needs to pass. |
| Context | The rule needs the call context, such as block time or the contract address. |
| After | The check sees the result of elaboration. Only supported types, expressions and effects in the result qualify. |
| No | No direct rule here, or the operation lies outside a call. |
| Refused | Elaboration rejects this spelling before the check. |

A label describes a form, not a certificate for the linked module. For example, the checker accepts only Native, Bool, UInt and 32-byte fields in ledger records. A Merkle tree or numbered set excludes the whole contract. Event payloads must be empty or one Bytes32. A literal guard fails the check even when the action has a rule. The [expression rules](../proofs/ConfidentialTokenNativeLocate.lean) cover some intermediate Jubjub values. They do not add Jubjub fields to [ledger storage](../proofs/EffectCallValues.lean).

## Check the examples

Run `python3 scripts/check-language.py` from the repository root. The test reads Lean's active parser categories and matches each row to a syntax node. It checks the event table against `EventKind.fields` and builds the linked modules in a fresh directory.

The [label check](../scripts/language_coverage.py) maps syntax to checker rules and frontend expansions. [Lean cases](../scripts/LanguageCoverage.lean) exercise literals, hashes, byte conversions and storage shapes. These tests do not certify a whole example call. Review the mapping and prose when changing the compiler.

Run `lake env lean scripts/LanguageKinds.lean` after building `Noctium.Frontend` to list the parser kinds. See [checking the proofs](../proofs/README.md) for the separate proof commands.
