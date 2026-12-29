# Reusable modules

From a registered module to a contract. Import `Noctium.Modules`: it holds `specializeRequestWithSources` and `importedType`, which answer one request. The parts here are internal, and the code rules refuse an import of them from elsewhere. Their shared helpers are in `Noctium.Modules.Internal`.

| Part | Holds | Imports |
| --- | --- | --- |
| `Definition.lean` | What an author registers: members, imports, exports, `Registry`, `Request` | |
| `Limits.lean` | Size limits, refusals, sizes of names and types | |
| `DefinitionValidation.lean` | Registration, checks of a definition and of the registry | Definition, Limits |
| `Arguments.lean` | Types and numbers put in for parameters | Definition, Limits |
| `Instance.lean` | `ModuleInstance`, `Expansion`, lookup of a member, an import or an export | Definition, Limits |
| `InstanceKey.lean` | Canonical bytes and digest of an instance | Arguments, Instance |
| `Expansion.lean` | `expand`: from a root to all instances | DefinitionValidation, InstanceKey |
| `Operation.lean` | One entrypoint with its effects, inputs and returns | Instance, and `Helpers` for the leaves of a record |
| `ContractPlan.lean` | State, constructor and entrypoints of a root, and the finished contract | Operation |
| `Specialization.lean` | The generic circuits that a plan needs | Arguments, ContractPlan |
| `../Modules.lean` | `specializeRequestWithSources` and `importedType`, the entry points | Expansion, Specialization |
