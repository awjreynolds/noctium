# Specialization

This folder turns generic functions into the ordinary ones that [Helpers](../README.md) checks and compiles. A file imports only what stands above it in the table.

| File | Subject |
| --- | --- |
| `GenericProgram.lean` | The generic source, its limits, the requests and the results |
| `Session.lean` | The state of one specialization and its lookups |
| `TypeIdentity.lean` | The generated name of a specialized type |
| `TypeInstances.lean` | Type and number arguments become concrete types |
| `SourceChecks.lean` | The bounded check of the generic source |
| `AggregateCasts.lean` | Generated helpers and casts to nominal aggregates |
| `DeclarationInstances.lean` | A generic function becomes an ordinary one |
| `SignatureArtifact.lean` | The signature file: build, read and check |
| `../Specialization.lean` | The entry points |

Shared names stand in the namespace `Noctium.Helpers.Specialization.Internal`. Outside the folder, import `Noctium.Helpers.Specialization`.
