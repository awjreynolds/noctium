# The compiler library

Everything that turns a contract into files, in Lean. [How the compiler works](../docs/compiler.md) explains the stages. For one balance write from start to end, follow the [reading path](../docs/review/reading-path.md).

No file here imports `proofs/`, `tests/` or `examples/`. `Cli.lean` and one file in `Backend/` import a part of `Verification/`; the rest of the compiler does not.

| Stage | Files |
| --- | --- |
| Start | `Cli.lean`, `ContractPackage.lean`, `Installation.lean`, `Testing.lean`, [`Testing/`](Testing/README.md) |
| 1. Elaborate: syntax | `Frontend.lean`, `Frontend/`, `Authoring.lean`, `Authoring/`, `Modules.lean`, [`Modules/`](Modules/README.md) |
| 1. Elaborate: helpers and library | `Helpers.lean`, `Helpers/`, `CallContinuations.lean`, `Claim.lean`, `Crypto/`, `Midnight/`, `ShieldedBurn.lean` |
| Typed contract | `IR.lean`, [`IR/`](IR/README.md), `Limits.lean`, `Core.lean`, `Types/`, `ScalarPolicy.lean`, `Foreign.lean`, `Field.lean`, `Merkle.lean`, `ExpressionNames.lean`, `GuardedExpression.lean`, `NativeExpression.lean` |
| Meaning of a typed contract | `Semantics.lean`, `Semantics/`, `Evaluation.lean` |
| 2. Validate | `AsciiNames.lean`, `Disclosure.lean`, `ComponentDisclosure.lean`, `AddressRole.lean`, `Target.lean` |
| 3. Prune | `Passes.lean` |
| 4 to 7. Lower, remove repeats, gate | [`Backend/`](Backend/README.md) |
| The rows of a circuit file: types, reader and meaning | `Zkir/` |
| 7 and 8. Choose, print and accept files | `Compile.lean`, `Compile/`, `ArtifactRole.lean`, `PlanFields.lean`, `Wire.lean`, `StateLayout.lean`, `EntryPointHash.lean` |
| Commands: evaluate the source, write the accepted files | `Compiler.lean` |
| List public observations and their private inputs | `PublicCheck.lean`, `PublicView.lean` |
| Private values for the host | `Witness.lean`, `Witness/`, `Control.lean` |
| Client code | `RustBinding.lean`, `TypeScriptBinding.lean` |
| Moving to a new contract version | `Migration.lean` |
| Proofs about the library | `Verification.lean`, `Verification/` |
