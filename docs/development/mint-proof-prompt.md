# Astra Medium assignment for the guarded mint proof

Start a new Astra Medium session in the Noctium checkout with the text below. The [roadmap](../ROADMAP.md) records what follows this assignment.

```text
Deliver the first guarded mint proof on awjreynolds/noctium. Act as the single coordinator. Create or resume one persistent goal if supported. Work through implementation, independent review and integration within the permissions granted to this session. Stop at the proof boundary below. Do not build a software factory, add automation, expand Compact comparisons or create a backlog.

Start on current canonical main. Read AGENTS.md, docs/ROADMAP.md and the repository contribution rules. Check active changes and ownership under #96, #100 and #105. Reuse existing work and avoid duplicate issues. Preserve unrelated edits. Verify the baseline before editing. If main has moved, locate the actual remaining gap before assigning workers.

Prove a fact about the effects of OpenZeppelinPort.ConfidentialToken.mint in examples/openzeppelin/ConfidentialToken.lean. Start from mintEntry in proofs/ConfidentialTokenMintSupply.lean and the production specification evaluator in Noctium/Semantics.lean. The existing proof covers only the final supply read and write. Deliver these results together.

1. Prove the actual entry name and effect/guard alignment. Split immediately before the last two effects. Run the prefix with its actual guards and prove the last two guards are absent. Prove equality of the entire guarded run to the guarded prefix bound to mintSupplySuffix through the resulting environment and state. Preserve prefix errors. Never assume this equality. Using runEffectsWithEnv on the whole list silently runs conditional resets. Check the hypotheses of any fold lemma before reusing one.

2. Prove a successful prefix preserves the entering totalSupply cell and value binding. Derive the lookup facts from the actual effects. Do not assume the intermediate supply equals the original. Reuse mint_supply_suffix_representable and mint_supply_suffix_overflow. For arbitrary canonical UInt128 inputs under explicit context assumptions, show an exact mathematical sum when representable and rejection on overflow. Frame the final write relative to the prefix result. Earlier effects intentionally change the recipient account.

3. Exhibit a successful guarded run with an existing memo and credit epoch 5. Show the new memo precedes the old one and the epoch reaches 6. With max = 2^128 - 1, show successful prefixes for (supply, value) = (max - 1, 1) and (max, 1). Require final supply max for the first and the exact error "scalar conversion exceeds unsigned bound" for the second. Show the stale case reaches the intended guard and returns no successor. Challenge a guard or supply update in an isolated negative case and confirm a meaningful failure. Keep test-only cryptographic assumptions visible. Use proofs/ConfidentialTokenMemoVerification.lean for fixture ideas.

This is a source effects proof. Treat circuit outputs as inputs at this boundary. Do not claim whole Entrypoint.run correctness, encryption correctness, mint authorization, native preservation, atomic ledger settlement or privacy. Keep those obligations explicit. No sorry, admissions, new axioms, vacuous premises or weakened checks. Inspect the transitive axioms of the new theorems and enforce the repository proof policy.

Move quickly. Agree on the Lean declarations once. If parallelism helps, assign separate files to a guarded execution worker, a supply and framing worker, and a concrete example worker. Use Sol for the difficult proof and Luna Max for bounded tasks when available. Reserve an independent reviewer. No worker gets credentials or pushes. Share only the authorization granted in this session. One writer owns each file and one process prepares shared Lake outputs. Reuse compiled imports and real theorem results. Do not wait for unrelated work.

Start the focused local check from the repository root.
lake build Noctium.Frontend Noctium.Semantics &&
mkdir -p .lake/build/lib/lean/examples/openzeppelin &&
lake env lean -o .lake/build/lib/lean/examples/openzeppelin/ConfidentialToken.olean examples/openzeppelin/ConfidentialToken.lean &&
lake env lean proofs/ConfidentialTokenMintSupply.lean

Rebuild changed imports in dependency order. Emit imported proof modules with lake env lean -o under .lake/build/lib/lean/proofs. Run a fresh Lean process on every final theorem file. Record names, assumptions, commands, timings and the negative result. Ask the independent reviewer to challenge the guard split, arbitrary-state reasoning and non-vacuity on the integrated revision. Fix findings and replay affected proofs.

Keep one coherent PR. Publish once local checks and independent review pass. Use the existing lightweight GitHub checks. Run broader local checks only for a changed execution boundary or diagnosed failure. Never substitute a green PR for a Lean proof. Verify head, merge requirements and permissions, then merge when authorized and confirm main and issue closure. If externally blocked, retain the tested revision and report the precise remaining action. End with what is proved, what is assumed, and the next unsupported boundary.
```
