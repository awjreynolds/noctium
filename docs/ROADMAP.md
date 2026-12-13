# Noctium roadmap

We chose Lean so an author could state a financial rule beside a contract, prove the rule over the code people run, and give an auditor a way to check the link to Midnight. Start with one question. If a mint succeeds, did the recipient receive exactly the amount added to public supply?

**The next mint proof needs to connect recipient credit to supply.** The guarded effects proof takes circuit outputs as inputs. The whole source operation still needs a proof linking those outputs to the pending funds credited to the recipient. [First proof assignment](development/mint-proof-prompt.md) · [Release criteria](compatibility/GOAL.md#delivery-goals-and-exit-gates) · [Live work and ownership](https://github.com/awjreynolds/noctium/issues/1)

## Where the evidence stops

- The [220 accepted capabilities](compatibility/native-220.md) establish specific observed behaviours. Counting them tells us nothing about how many operations have a preservation theorem.
- [BoundedScalars.apply](../proofs/BoundedScalarsOperation.lean) has source completeness and soundness for arbitrary satisfying assignments under explicit assumptions, including initial state and byte identity. Its [offline proof](development/bounded-scalars-proof-binding.md) accepts 510 and rejects 509. The [macOS and Linux cold builds](development/bounded-scalars-cold-proof-replay.md) ran on one physical host. All 15 fields matched, including the verifier key and ordered public statement. [Finalized operation identity](https://github.com/awjreynolds/noctium/issues/101) stays open.
- For [ConfidentialToken.mint](../examples/openzeppelin/ConfidentialToken.lean), [mint_guarded_success](../proofs/ConfidentialTokenMintEffects.lean) proves every successful source effects run adds the entering value to public supply exactly, given canonical UInt128 operands and the native field modulus. After a successful prefix, overflow fails at the checked cast. The [native examples](development/confidential-token.md) leave compiler preservation and settlement open.

## Proof order

1. **Guarded effects.** The [guarded split](../proofs/ConfidentialTokenMintGuarded.lean) preserves prefix errors. The [prefix proof](../proofs/ConfidentialTokenMintFrame.lean) preserves the entering supply and amount through recipient updates. The [examples](../proofs/ConfidentialTokenMintExamples.lean) cover an existing memo, epoch 5 advancing to 6, a stale epoch, the last representable sum and first overflow.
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

## Outstanding evidence

- [Four-parent List replay](development/native-client.md#four-parent-list-replay-on-ledger-9101) reproduces the finalized states. The original receipt failure in [#791](https://github.com/awjreynolds/noctium/issues/791) still needs the signed transaction, bound prediction and canonical block data.
- [Android qualification](https://github.com/awjreynolds/noctium/issues/1598) requires a booted ARM64 emulator before the packaged witness replay and Kotlin List pages. Map and Set pages follow List acceptance.
- [Private OpaqueBytes disclosure](https://github.com/awjreynolds/noctium/issues/1602) needs a release policy and preservation theorem. The requested success vector `[0, 255, 0]` ends in zero. Both [reference and native checks](development/deep-opaque-bytes-trailing-zero-receipt.json) reject this encoding. Keep the rejection and use `[0, 255, 1]` for a nonempty success case once the owner approves the change.

## Delivery decisions

Choose the smallest missing theorem that changes a claim above. Run its Lean dependencies and focused rejection cases locally. On each merged change, record the exact proposition, assumptions, example, rejected change, revision and next unsupported boundary. Keep source proof, compiler preservation, native verification and settlement distinct. Use the [assurance roadmap](https://github.com/awjreynolds/noctium/issues/94) for release decisions.

Measure time from first edit to checked theorem and from review-ready head to green PR. Reuse unchanged evidence, run independent checks concurrently and investigate slow steps before adding infrastructure. [Full integration](../CONTRIBUTING.md#development-checks) stays available on demand. Compact serves as a diagnostic reference. The work here is contract correctness, compiler preservation and execution.
