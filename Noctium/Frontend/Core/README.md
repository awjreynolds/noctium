# Core contract syntax

[`../Core.lean`](../Core.lean) imports Contract, Commands and ModuleCommands.

Follow `Circuits` to [the disclosure checks](../../Disclosure.lean). For coin rules, see `Storage` for declarations, `Coins` for ownership, `CoinState` for storage and `Returns` for returns.

Add a statement to `nlstatement` in `Grammar` and lower the statement in `Statements`. For a new expression, add grammar in `Frontend/Syntax/`, a reader in `Frontend/Surface/` and lowering in the matching `Expression/` family.

## From an `assert` to the check and back to its text

The condition and the text go separate ways.

1. **The check.** `Effects` drops the text and turns the condition into `Effect.require`. [AppendEffect.lean](../../Backend/Impact/AppendEffect.lean) adds it to the guards of the plan. [Zkir/Circuit.lean](../../Backend/Zkir/Circuit.lean) writes one `assert` row for each guard. An `assert` in a circuit goes to that last step directly.
2. **The text.** `Statements` hands the same source to `sourceAssertions` in `Circuits`, which keeps each text with its file, line and column. `Contract` registers the list under the contract and its entry. [Metadata.lean](../../Compile/Metadata.lean) writes the list into the metadata for the Rust client. [Testing.lean](../../Testing.lean) reads the registered list for `noctium test`.

After a refused step of an entry, `noctium test` finds the text by its place in the source. For a condition of the circuit, [`RuleSites`](../RuleSites.lean) keeps the text beside the index of its condition, because a `let` also adds conditions. `Circuits` and `Constructor` register these sites. A wallet circuit gets them from [the lowering](../../Helpers/LoweringState.lean). The Rust client counts through the guards of the plan. So keep the place, the number and the order of both lists the same.

## Files

| File | Subject |
| --- | --- |
| [`Registry.lean`](Registry.lean) | Store circuit, witness, migration, control and module registrations. Imports the original dependencies. |
| [`Grammar.lean`](Grammar.lean) | Define contract syntax, state forms, statements and command spellings. Imports Registry. |
| [`Documentation.lean`](Documentation.lean) | Attach Lean doc comments to declarations and members for hover and entry reports. Imports Grammar. |
| [`Expressions.lean`](Expressions.lean) | Check source types, tuples, interface values and circuit expressions. Imports Grammar. |
| [`Paths.lean`](Paths.lean) | Check ledger payloads and lower tree, collection and Merkle paths. Imports Expressions. |
| [`Circuits.lean`](Circuits.lean) | Check circuit disclosure, address traces and assertions and elaborate circuit declarations. Imports Documentation and Expressions. |
| [`Entry.lean`](Entry.lean) | Own EntryEffects, CoinBinding, entry scopes, guards and nominal path adapters. Imports Paths Circuits. |
| [`MerkleLeaves.lean`](MerkleLeaves.lean) | Encode Merkle leaf values and lower typed tree writes. Imports Entry. |
| [`Operations.lean`](Operations.lean) | Bind ledger reads and lower counters, lists, token mints and resets. Imports MerkleLeaves. |
| [`Records.lean`](Records.lean) | Lower defaults, sets, composite writes and named record lookups. Imports Operations. |
| [`Events.lean`](Events.lean) | Resolve commitment claims and encode event payloads. Imports Operations. |
| [`Coins.lean`](Coins.lean) | Track shielded coin ownership, checkpoints, spending, merging and minting. Imports Operations. |
| [`Effects.lean`](Effects.lean) | Lower ledger effects, commitment claims and event emissions. Imports Records Events Coins. |
| [`NominalPositions.lean`](NominalPositions.lean) | Check nominal field positions in map paths, set keys and effects. Imports Entry. |
| [`CoinState.lean`](CoinState.lean) | Read and update stored coins and dispatch entry effects. Imports Effects. |
| [`Statements.lean`](Statements.lean) | Thread entry state through local bindings, loops, calls and statement recursion. Imports CoinState NominalPositions. |
| [`Returns.lean`](Returns.lean) | Build Maybe, Either, coin and ordinary entry returns. Imports Coins. |
| [`Covers.lean`](Covers.lean) | Give a subtraction 0 to take away when the `assert` above it that covers it is false. Imports Entry. |
| [`Fields.lean`](Fields.lean) | Decode ledger records and composite Merkle fields. Imports Operations. |
| [`ConstructorInputs.lean`](ConstructorInputs.lean) | Read constructor patterns, scalar list declarations, witnesses and initializer operands. Imports Fields. |
| [`Constructor.lean`](Constructor.lean) | Check constructor inputs and elaborate state initialization. Imports Statements ConstructorInputs. |
| [`Storage.lean`](Storage.lean) | Expand Merkle, aggregate and coin state schemas and imported map types. Imports ConstructorInputs. |
| [`EntryChecks.lean`](EntryChecks.lean) | Check names, resolve entry circuits and restrict ledger function bodies. Imports Grammar. |
| [`StateDeclarations.lean`](StateDeclarations.lean) | Resolve state declarations into schema, field types and constructor syntax. Imports Storage. |
| [`Contract.lean`](Contract.lean) | Bind helpers, entries and constructor and register the checked contract. Imports Returns Constructor Covers EntryChecks StateDeclarations. |
| [`Commands.lean`](Commands.lean) | Register migration, interface, helper, control and witness commands. Imports Operations. |
| [`ModuleCommands.lean`](ModuleCommands.lean) | Rebuild module sources and emit specialized declarations. Imports Circuits. |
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
