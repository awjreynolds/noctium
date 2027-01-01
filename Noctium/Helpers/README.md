# Helpers

A helper is an ordinary function of a contract. This folder checks the source tree of such functions and compiles it to the IR. A file imports only what stands above it in the table.

| File | Subject |
| --- | --- |
| `Program.lean` | The source tree, its operations and their signatures |
| `SourceLimits.lean` | Failure text, resource limits, checks of names and ranges |
| `ResultTypes.lean` | How result types relate and widen |
| `AggregateLayout.lean` | Leaves, paths, projections and inputs of composite values |
| `LoopPatterns.lean` | Which loop bodies stay flat, and the depth that this saves |
| `SourceChecks.lean` | The bounded check of the whole source, before any recursion |
| `LoopExpansion.lean` | A loop becomes its iterations, within the node budget |
| `NameResolution.lean` | Overloads, lookup by identity, witness signatures |
| `TermTypes.lean` | Type, effects and nominal identity of a term |
| `DeclarationChecks.lean` | A body and a declaration, and the declarations that it reaches |
| `ProgramAnalysis.lean` | The prepared program, purity and the budgets of the call graph |
| `LoweredValues.lean` | A value as typed expressions, its conversions and its selection |
| `LoweringState.lean` | Fresh names, guards, ledger effects and witness calls while lowering |
| `WitnessArguments.lean` | A witness call: its arguments, its private inputs and the recorded request |
| `ScalarOutputs.lean` | A group of scalar outputs |
| `TermLowering.lean` | The one recursion that lowers terms, calls and bodies |
| `../Helpers.lean` | Compiles a helper to a circuit, an entrypoint or a constructor |
| `Trace.lean` | A deterministic evaluator for tests |
| `ParameterBindings.lean` | Two theorems on the binding of a parameter |
| `Iteration.lean`, `MerklePath.lean`, `Wire.lean` | Helper programs that the compiler builds |
| `Specialization.lean` | Generic functions become ordinary ones, see [its parts](Specialization/README.md) |

The place that binds a name adds all assertions of its value. Each read of the name copies them again. Nested folds, calls and branches multiply these copies, so `readName` counts them. When a circuit would copy more than 2048 assertions, it is lowered again without any copy. Other circuits keep their copies, because a changed circuit has another key. Another limit can change the keys of contracts whose count lies between the two limits.

A name that several files share, and nobody else should use, stands in the namespace `Noctium.Helpers.Internal`. [The code rules](../../docs/development/code-rules.md#internal-names-of-a-divided-module) refuse it elsewhere. Outside the folder, import `Noctium.Helpers`, `Noctium.Helpers.Specialization` or a module that `internal-modules.json` lists as public.
