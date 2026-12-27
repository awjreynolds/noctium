# Noctium roadmap

The current target is Midnight Ledger 10.1.0.0-rc.2 and ZKIR 4.0.0-rc.2. Work here is local. No public deployment or independent audit accompanies this tree.

## First closed trial

Start with the [token guide](guide/README.md) and the [local macOS arm64 build](../scripts/release/local-install.md). The directory includes Lean, a pinned Lake dependency and a native replay helper. The release checks local checksums. Distribution, signatures, Linux packaging and an outside trial still need evidence.

The trial asks a newcomer to create a project, write a typed test, observe a real failure and repair the contract. The [examples](../examples/README.md) include a stale price refusal, balance maps and a seeded reservation failure. Replay checks selected calls against compiled circuits. It generates no transaction proof.

## Research preview

Before opening a local preview, demonstrate a proved project rule, a dishonest-prover check, one real offline proof and a reproducible signed release. Publish the supported operations and limits, measure installation and run outside trials. Exercise a constructor, map, set and counter through replay, proof generation and bindings before extending deployment.

The checkout generates a verification report from a public brief, imports, emitted operations, available tests and theorem dependencies. Rechecking compares local evidence. A declaration of replacement authority does not establish deployed authority. The local deployment guard refuses missing choices and unsupported signers. General deployment and chain readback are open.

## Proof goals

Connect the author's rule to the compiled operation under explicit assumptions. See [mint completeness](../proofs/ConfidentialTokenMintCompleteness.lean) and [mint preservation](../proofs/ConfidentialTokenMintPreservation.lean) for a specific operation.

## Where the evidence stops

The guide proves arithmetic. A registered policy identifies a source proposition. Neither result proves the whole compiler. [Capability evidence](compatibility/native-220.md) concerns individual observations. An operation listed in a verification report need not have run in a test.

## Proof order

Check premises and positive examples first. Prove source behaviour, then circuit correspondence and preservation for each named operation. Check emitted bytes and runtime assumptions separately. The [review path](review/reading-path.md) identifies the trusted code for one registration.

## One TypeScript client for Node.js and browsers (G5)

Node uses the internal C ABI. Browser work has separate evidence. A developer preview depends on Ledger 10 on Preview, an outside rebuild and a rehearsed profile upgrade. Private-state recovery, migration, fees and resource limits need deployment tests.

Swift, Kotlin and C/C++ hosts: Paused until after 1.0. Shared ABI code used by Node and tools stays maintained.

## 1.0

Require a final Ledger 10 release on a public network, a stated scope for source-to-circuit proofs and two releases following the compatibility rule. Prepare a measured core and a readable theorem inventory for compiler review. Independent audit report and closure of findings are release requirements.
