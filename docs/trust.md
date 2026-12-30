# What you have to trust

Lean checks one exact statement under its assumptions. This page lists the assumptions and limits of the results described here. If one item is wrong, a proved result can still be false in practice.

## In Lean

| You trust | For what | What supports it |
| --- | --- | --- |
| Lean's kernel, 4.35.0 | It accepts only valid proofs. | The theorems on [the theorem page](proofs.md) use three axioms: `propext`, `Classical.choice` and `Quot.sound`. A script refuses any other in these theorems. |
| Lean's compiler | The Noctium compiler and the checks run as compiled programs. | Tests |
| Elaboration | The typed contract says what the contract text says. | Tests cover selected cases. Read the typed contract if this matters to you. |
| [Three fast functions](development/assurance.md#unproved-functions-in-the-compiled-circuit-check) in the gate | They are assumed to return the same result as the proved versions. | Tests. The whole-call check does not call them. |
| Your own rule | A theorem says what you meant. | Only you can check this. |

## Our models of Midnight

A theorem about a compiled file uses a Lean model of Midnight. No theorem says that a model equals Midnight's code. They were compared by reading, and tests run both on selected examples. For a circuit row of a compiled file, such a test runs the program that an honest prover uses. It does not give hostile values to the constraints. Some [proof tests](compatibility/zkir-overloads.md#proofs) do that, but on circuits that the tests build themselves. For ZKIR there is a [recorded comparison](development/private-claim-lowering-proofs.md) of nine instructions. Three AI agents made it, not persons.

| Model | Read against | The build uses |
| --- | --- | --- |
| Ledger instructions, including equality and event size limits, [EffectCallMachine.lean](../proofs/EffectCallMachine.lean) | `midnight-ledger` at `e95ea68` | `midnight-ledger` at `e95ea68`, tag `ledger-10.1.0.0-rc.2` |
| ZKIR rows, [Meaning.lean](../Noctium/Zkir/Meaning.lean) in the whole-call check and [NativeRelation.lean](../Noctium/Verification/NativeRelation.lean) in the scalar proofs | `midnight-zkir` at `57039d9` | `midnight-zkir` at `57039d9`, tag `zkir-4.0.0-rc.2` |

The [rc.2 comparison](compatibility/effect-machine.md) found agreement on 360,006 ledger programs, 386 boundary cases, 34 cases about field values and alignments, 547 cell and record sizes and 2,202 ZKIR cases. These tests give evidence for the models. They do not prove equivalence.

The ledger model refuses equality when both serialized operands exceed 64 bytes. A successful log omits the event if its data exceeds 1,024 bytes. The whole-call checker bounds the count operands and declared event payloads. The proofs establish those bounds for the modeled calls.

The ledger model also leaves out gas and the stack limit. It has no Merkle tree. The [composition page](compatibility/compositions.md#state-effects) lists what the whole-call check refuses for this reason.

## Midnight and the host

| You trust | For what | What supports it |
| --- | --- | --- |
| Midnight's proof system and its public parameters | Making a proof for a false statement is too much work for any real attacker, under Midnight's assumptions. | Midnight's own work |
| Midnight's proofs and commitments | They hide the private values. The [private claim proof](../proofs/PrivateClaimNativePrivacy.lean#L108) compares the public values, public reads and ledger instructions of two successful calls. The [general source rule](../Noctium/Verification.lean#L98) does not compare reads. | Midnight's own work |
| Hash and curve functions | They behave as each theorem assumes. Different inputs with the same hash exist, but finding them is too much work for any real attacker, under Midnight's assumptions. | Midnight's own work. The [main theorem](compiler.md#the-main-theorem) assumes no law about hashes. |
| The ledger and its nodes | They run the rules and report the true state. | Runs on a local network. The local node uses ledger 10.1.0.0-rc.0, not the target version. |
| The [Rust host](../runtime/README.md) | It reads the two files correctly, makes the proof and keeps private values private. | Tests |
| The build tools and packages | They arrive unchanged. | Pinned versions and digests |

## What no result here covers

- Secrets that leak through timing, logs, failed calls or the bytes of a proof.
- The first state and the installed key of a deployed contract. Deployment tests read both back and compare them. No proof covers them.
- A public network. This repository has no record of such a run for the current target.
- An independent audit. None comes with this version. The [review pack](review/README.md) describes an older commit and lists its known gaps.
