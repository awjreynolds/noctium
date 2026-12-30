# Where to start

> Some results on this page are not confirmed for the current target, Ledger 10.1.0.0-rc.2 with ZKIR 4.0.0-rc.2. They were recorded with an earlier compiler build or an earlier Midnight version, or still need a review. The version of a result is known only where the page names it. The [open list](../compatibility/pending-evidence.json) names each one.

For a worked contract, open examples/openzeppelin/ConfidentialToken.lean. For one balance write, follow docs/review/reading-path.md. For the review scope and the age of the evidence, start at docs/review/README.md.

## From Lean to two files

Under Noctium, [Frontend/Core](../../Noctium/Frontend/Core/README.md) turns syntax into typed terms. Start with Grammar for syntax, StateDeclarations for storage and Contract for entries. Authoring.lean supplies source forms. Helpers/ checks and compiles the functions of a contract; [its README](../../Noctium/Helpers/README.md) names each file. Look in [IR/](../../Noctium/IR/README.md) for the representation, Types/ for composite values, Disclosure.lean for release policy and Passes.lean for pruning. Evaluation.lean and Semantics.lean describe execution on the source side.

Compiler.lean owns artifact selection, plan JSON and file writes. Follow compileArtifacts into Backend/README.md for the circuit and ledger plan. Witness/ and Control.lean describe host requests. RustBinding.lean and TypeScriptBinding.lean produce client interfaces. Cli.lean and Testing.lean serve project authors.

## From files to a call

Under runtime/src, artifacts.rs reads bundles and circuit_keys.rs handles keys. For a wallet prompt follow witness_execution.rs into control/session/advance.rs and control/session/exchange.rs. The interpreter runs tasks in control/session/step.rs. For a wrong ledger value start in preparation.rs at PreparationCursor, then inspect state_layout.rs and root_layout.rs. For a wrong public statement follow assembly.rs and proof.rs. For submission and recovery see localnet.rs, client.rs and lifecycle.rs. The project runner lives in bin/noctium-replay.rs.

## From a claim to evidence

Noctium/Verification/ models what artifact bytes mean. Start with proofs/ConfidentialTokenRegisterNative.lean for the registration claim. Follow its imports to find the checker and premises. Look in scripts/proofs/ for replay drivers and runtime/tests/ for native cases. A proof about a decoded program still needs a link to the deployed bytes and the actual processor.
