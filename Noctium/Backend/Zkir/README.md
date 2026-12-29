# ZKIR lowering

This folder turns an entrypoint into the rows of its circuit. A file imports only what stands above it in the table. The capacity files prove that a step never writes more output slots than it reserved.

| File | Subject |
| --- | --- |
| `Checks.lean` | The refusal of a source and the check of a finished program |
| `Rewrites.lean` | The typed rows, and the removal of repeated ones |
| `Outputs.lean` | The output slots of each row |
| `State.lean` | One row, the lowering state, reuse of earlier results, bytes as field elements |
| `Scalars.lean` | Inputs, scalar and curve operations |
| `ScalarCapacity.lean` | Each scalar step keeps the bound on output slots |
| `PointCapacity.lean` | The same for curve points |
| `Digests.lean` | Hash digests as field elements, and the persistent hash |
| `Bytes.lean` | Encoding, reverse, slice, join and one byte of byte strings |
| `Inputs.lean` | Reads of inputs, and the names that stand for them |
| `Expression.lean` | The recursion over all expressions |
| `Circuit.lean` | Constraints, returns and the body of a circuit without a ledger |
| `BytesCapacity.lean` | The same for byte strings |
| `ForeignCapacity.lean` | The same for foreign curves |
| `BindingCapacity.lean` | The same for let and assert |
| `BytesExpressionCapacity.lean` | The same for byte expressions |
| `ScalarExpressionCapacity.lean` | The same for scalar and curve expressions |
| `ExpressionCapacity.lean` | The same for every expression, by one induction |
| `Ledger.lean` | Ledger reads and instructions, and the body of an entrypoint |
| `../Zkir.lean` | The compiled program of a circuit and of a ledger call |
