# What you have to trust

A proof removes doubt about one statement. This page lists what stays outside every proof here. If one item is wrong, a proved result can still be false in practice.

## In Lean

| You trust | For what | What supports it |
| --- | --- | --- |
| Lean's kernel, 4.35.0 | It accepts only valid proofs. | The theorems on [the theorem page](proofs.md) use three axioms: `propext`, `Classical.choice` and `Quot.sound`. A script refuses any other. |
| Lean's compiler | The Noctium compiler and the checks run as compiled programs. | Tests |
| Elaboration | The typed contract says what the contract text says. | Tests. Read the typed contract if this matters to you. |
| [Three fast functions](development/assurance.md#unproved-functions-in-the-compiled-circuit-check) in the gate | They return the same result as the proved versions. | Tests. The whole-call check does not call them. |
| Your own rule | A theorem says what you meant. | Only you can check this. |

## Our models of Midnight

A theorem about a compiled file uses a Lean model of Midnight. No theorem says that a model equals Midnight's code. They were compared by reading, and tests run both on selected examples. For ZKIR there is a [recorded comparison](development/private-claim-lowering-proofs.md) of nine instructions. Three AI agents made it, not persons.

| Model | Read against | The build uses |
| --- | --- | --- |
| Ledger instructions, without two size limits, [EffectCallMachine.lean](../proofs/EffectCallMachine.lean) | `midnight-ledger` at `a2b3012` | `midnight-ledger` at `e95ea68`, tag `ledger-10.1.0.0-rc.2` |
| ZKIR rows, [NativeRelation.lean](../Noctium/Verification/NativeRelation.lean) | `midnight-zkir` at `57039d9` | `midnight-zkir` at `57039d9`, tag `zkir-4.0.0-rc.2` |

The two ledger commits differ. Their `onchain-vm/src` and `onchain-runtime/src` directories are identical, so the instructions that were read are the ones in the build.

We ran the ledger model and Midnight's code on the same programs. They agreed on 360,001 generated programs and differed on five that we wrote by hand. In three of the five the model is stricter than the ledger. In the other two it is more generous, because it does not know two size limits:

- The ledger refuses an equality test on values above a size limit. The model runs the test.
- The ledger writes no event when the payload is above a size limit. The model writes the event.

So the main theorem is about the model, and these two limits are missing in it. We have not yet shown that no accepted contract reaches the limits. A repair is under way.

The ledger model also leaves out gas and the stack limit. It has no Merkle tree. The [composition page](compatibility/compositions.md#state-effects) lists what the whole-call check refuses for this reason.

## Midnight and the host

| You trust | For what | What supports it |
| --- | --- | --- |
| Midnight's proof system and its public parameters | Making a proof for a false statement is too much work for any real attacker, under Midnight's assumptions. | Midnight's own work |
| Hash and curve functions | They behave as each theorem assumes. Different inputs with the same hash exist, but finding them is too much work for any real attacker, under Midnight's assumptions. | Midnight's own work. The [main theorem](compiler.md#the-main-theorem) assumes no law about hashes. |
| The ledger and its nodes | They run the rules and report the true state. | Runs on a local network. The local node uses ledger 10.1.0.0-rc.0, not the target version. |
| The [Rust host](../runtime/README.md) | It reads the two files correctly, makes the proof and keeps private values private. | Tests |
| The build tools and packages | They arrive unchanged. | Pinned versions and digests |

## What no result here covers

- Secrets that leak through timing, logs, failed calls or the bytes of a proof.
- A public network. None has run the current target with Noctium.
- A review by somebody outside the project. The [review pack](review/README.md) is ready for one.
