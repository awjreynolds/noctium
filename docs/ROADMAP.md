# Noctium roadmap

We chose Lean so an author could state a financial rule beside a contract, prove the rule over the code people run, and give an auditor a way to check the link to Midnight. Start with one question. If a mint succeeds, did the recipient receive exactly the amount added to public supply?

**Work first on the Lean proof for mint.** The current proof covers supply arithmetic. The recipient credit and the rest of the operation need separate evidence. [Start the next proof](development/mint-proof-prompt.md) · [Release criteria](compatibility/GOAL.md#delivery-goals-and-exit-gates) · [Live work and ownership](https://github.com/awjreynolds/noctium/issues/1)

## Where the evidence stops

- The [220 accepted capabilities](compatibility/native-220.md) establish specific observed behaviours. Counting them tells us nothing about how many operations have a preservation theorem.
- [BoundedScalars.apply](../proofs/BoundedScalarsOperation.lean) has source completeness and soundness for arbitrary satisfying assignments under explicit assumptions, including initial state and byte identity. Its [offline proof](development/bounded-scalars-proof-binding.md) accepts 510 and rejects 509. [Independent cold builders](https://github.com/awjreynolds/noctium/issues/2654) and [finalized operation identity](https://github.com/awjreynolds/noctium/issues/101) are separate obligations.
- [ConfidentialToken.mint](../examples/openzeppelin/ConfidentialToken.lean) already has [a proof of its final supply read and write](../proofs/ConfidentialTokenMintSupply.lean) and [native examples](development/confidential-token.md). A successful example leaves the universal claim open.

## Proof order

1. **Guarded effects.** Connect the actual mint checks, conditional resets and writes to the proved supply update. Prove the prefix preserves the entering supply and amount. Show exact addition up to the UInt128 maximum, rejection above it and a stale epoch failing at its own check. Exhibit a successful effects run with supplied circuit outputs so the theorem cannot pass by excluding every call.
2. **Whole source operation.** Connect disclosure checks, circuit outputs, guarded effects and returns through [Entrypoint.run](../Noctium/Semantics.lean). Prove the amount credited to pending funds equals the increase in supply, specify allowed memo and epoch changes, and preserve unrelated accounts. State key, encryption and amount bounds. Treat the benchmark's ungated mint separately from production authorization. Prove privacy against a named observer, including what the public supply change reveals.
3. **Production compiler.** Construct a satisfying native execution for every admitted source success. Prove every satisfying assignment respects the source policy and ordered effects. Bind both directions to decoded ZKIR and Impact from the production build. Reject a dropped check, a swapped commitment and a changed write. Carry the same statement through offline verification and finalized ledger evidence before claiming deployment.
4. **Reuse.** Apply the same rules to transfer or burn, then to a separately authored caller. Reuse a lemma only after checking its premises on the new operation. The [Verity example in the authoring plan](https://github.com/awjreynolds/noctium/issues/100) informs proof style. Noctium's evaluator, compiler output and Midnight receipts determine what we claim.

## Six outcomes and how to measure them

The G numbers refer to the existing [release gates](compatibility/GOAL.md#delivery-goals-and-exit-gates). These outcomes share proofs. They do not form six parallel backlogs.

| Outcome | Evidence for completion | Existing work |
| --- | --- | --- |
| Financial correctness (G2, G4) | Prove transfers conserve value, only authorized mint and burn change supply, and failed calls commit no change. For a lending pilot, define prices, rounding, liabilities and oracle freshness. Prove authorized withdrawals preserve solvency and each required collateral ratio under stated price assumptions. Reject stale prices and a one-unit shortfall. | [Semantics #96](https://github.com/awjreynolds/noctium/issues/96), [privacy #98](https://github.com/awjreynolds/noctium/issues/98), [applications #100](https://github.com/awjreynolds/noctium/issues/100) |
| Verified composition (G3, G4) | Prove one committed mint advances the caller count exactly once and increases supply and recipient credit by the same amount. Bind both deployed identities and ordered arguments. Show replay, wrong recipient and callee failure leave no partial commit. Repeat with independently authored accounting or escrow. | [Cross-contract invariants #105](https://github.com/awjreynolds/noctium/issues/105) |
| Full native coverage (G1–G4) | Track each pinned instruction, type and ledger operation from typed source to checked native behaviour, including features beyond Compact. Record admitted combinations, rejections, proofs, ledger results and gaps separately. Complete every applicable row or document a supported replacement for deprecated behaviour. | [Coverage #25](https://github.com/awjreynolds/noctium/issues/25), [certificates #97](https://github.com/awjreynolds/noctium/issues/97) |
| Lower proving costs (G1, G6) | Prove preservation on the baseline and optimized relations. Measure rows, circuit size, proof-generation time and peak memory on identical inputs and hardware. Publish regressions. Claim a speedup only from repeated timing measurements with unchanged public bindings and failure behaviour. | [Costs #74](https://github.com/awjreynolds/noctium/issues/74), [optimization #93](https://github.com/awjreynolds/noctium/issues/93) |
| Independent audit (G6) | A second party replays exact Lean propositions in a fresh kernel, checks axioms, rebuilds the artifact and verifier key, and matches a finalized operation from a redacted bundle. A substituted artifact or receipt must fail. | [Reports #95](https://github.com/awjreynolds/noctium/issues/95), [identity #101](https://github.com/awjreynolds/noctium/issues/101), [review #102](https://github.com/awjreynolds/noctium/issues/102) |
| Mobile and embedded execution (G5) | Replay one authenticated witness-to-receipt flow across named hosts. Start embedded qualification with a Node-free witness and receipt check. Before running, pin the device, workload, RAM, storage and latency limits. Publish measured peaks and p95 latency, reject altered receipts and recover from interruption. Identify any remote prover and its trust boundary. | [Host qualification #99](https://github.com/awjreynolds/noctium/issues/99) |

Lending and embedded targets are proposed pilots. Choose their economic assumptions and hardware budgets before qualification. Neither blocks the first proof.

## Delivery decisions

Choose the smallest missing theorem that changes a claim above. Run its Lean dependencies and focused rejection cases locally. On each merged change, record the exact proposition, assumptions, example, rejected change, revision and next unsupported boundary. Keep source proof, compiler preservation, native verification and settlement distinct. Use the [assurance roadmap](https://github.com/awjreynolds/noctium/issues/94) for release decisions.

Measure time from first edit to checked theorem and from review-ready head to green PR. Reuse unchanged evidence, run independent checks concurrently and investigate slow steps before adding infrastructure. [Full integration](../CONTRIBUTING.md#development-checks) stays available on demand. Compact serves as a diagnostic reference. The work here is contract correctness, compiler preservation and execution.
