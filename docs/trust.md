# What you have to trust

If one of these assumptions is wrong, a proved result can still be false in practice.

## On your side

| You trust | For what | What you can do |
| --- | --- | --- |
| The code you compile | Compiling runs code on your computer, with your rights. | Compile only code you trust. |
| Your own rule | A theorem says what you meant. | Read the statement. |
| Secret codes | Nobody guesses, steals or loses a code that a contract accepts by its hash. | Use 32 random bytes. Keep them secret. |
| The digest of a bundle (compiled files and keys) | It comes from the bundle's author. | Ask the author directly, not where you got the bundle. A match does not mean correct files. |

## In Lean

| You trust | For what | What supports it |
| --- | --- | --- |
| Lean's kernel, 4.35.0 | It accepts only valid proofs. | [The theorems](proofs.md) use three axioms: `propext`, `Classical.choice` and `Quot.sound`. A script refuses any other. [A table](proofs.md#what-each-theorem-assumes) names the assumptions of each theorem. |
| `leanexport` and the second proof checker, `nanoda` | One exports the theorem unchanged, the other checks it correctly. | Used for [EitherKey](../examples/EitherKey/CLAIM.md). Both come with Lean. |
| Lean's compiler | It runs the Noctium compiler and the checks correctly. | Tests |
| Elaboration | The typed contract says what the contract text says. | Tests of selected cases |
| [Three fast functions](development/assurance.md#unproved-functions-in-the-compiled-circuit-check) in the gate | They return the same result as the proved versions. | Tests. The whole-call check avoids them. |

## Our models of Midnight

We compared Lean models with Midnight's code by reading both. No theorem proves agreement. Three AI agents performed the comparison for [nine ZKIR instructions](development/private-claim-lowering-proofs.md) without human review.

| Model | Read against | The build uses |
| --- | --- | --- |
| [Ledger instructions](../proofs/EffectCallMachine.lean) | `midnight-ledger` at `e95ea68` | `midnight-ledger` at `e95ea68`, tag `ledger-10.1.0.0-rc.2` |
| [Query context](../proofs/EffectCallTime.lean) | We assume slot 2 holds block time in Unix seconds as in [`context.rs`](https://github.com/midnightntwrk/midnight-ledger/blob/e95ea686c5c586be7607af360b24f8e296cf6114/onchain-runtime/src/context.rs#L853-L871). | `midnight-ledger` at `e95ea68` |
| ZKIR rows, for the [whole-call check](../Noctium/Zkir/Meaning.lean) and the [scalar proofs](../Noctium/Verification/NativeRelation.lean) | `midnight-zkir` at `57039d9` | `midnight-zkir` at `57039d9`, tag `zkir-4.0.0-rc.2` |

[Tests on rc.2](compatibility/effect-machine.md) found agreement on 360,006 ledger programs and 2,214 ZKIR cases. Those ZKIR cases check Midnight's witness calculation, not circuit constraints. The [emergency stop](guide/emergency-stop.md) and some [proof tests](compatibility/zkir-overloads.md#proofs) give the constraints false values. Only the stop compares the model.

The ledger model omits gas, the stack limit and the Merkle tree. See [whole-call refusals](compatibility/compositions.md#state-effects).

## Midnight and the host

"Midnight" as support means Midnight's own work.

| You trust | For what | What supports it |
| --- | --- | --- |
| Midnight's proof system | Making a proof for a false statement is too much work for any real attacker, under Midnight's assumptions. | Midnight |
| The makers of its public parameters | They kept no secret that lets them forge proofs. | Midnight. Our digests show only that the files are the same. |
| Midnight's key generation | The installed key is correct for the compiled circuit. | Midnight. A second run shows only that the key is the same. |
| The link between proof and transaction | A proof counts only for its own call, ledger instructions and stored state. A failed call changes nothing in the contract. | Midnight. Our [test](../examples/EitherKey/CLAIM.md#what-was-tested-not-proved) did not compare the two values that bind a proof to its call. |
| Midnight's proofs and commitments | They hide the private values. | Midnight. One [proof](../proofs/PrivateClaimNativePrivacy.lean#L108) compares the public values, reads and ledger instructions of two successful calls. The [general rule](../Noctium/Verification.lean#L98) leaves out reads. |
| Hash and curve functions | Each theorem states its assumptions. Finding two inputs with one hash, or a random input from its hash, is too much work for any real attacker, under Midnight's assumptions. | Midnight. The [main theorem](compiler.md#the-main-theorem) assumes no law about hashes. Check the shared `ctx` functions against Midnight separately. |
| The ledger and its nodes | They run the rules and report the true state. | Runs on a local network. The local node uses ledger 10.1.0.0-rc.0, not the target version. |
| The ledger's rule for replacing a contract | Only the keys chosen at deployment can do it. Without keys, nobody can. Later ledger versions keep all rules. | Local runs read the chosen keys back. |
| The [Rust host](../runtime/README.md) | It reads the two files correctly and keeps private values private. | Tests |
| The build tools and packages | They arrive unchanged. | Pinned versions and digests |

## What no result here covers

- Secrets that leak through timing, logs, failed calls or the bytes of a proof.
- The first state and the installed key. Deployment tests only read them back.
- A stored state that breaks the form a proof assumes, such as one row for each account.
- A new run for this commit. A person starts the long proof replays, the real proofs and the network runs. A stored record shows an earlier run.
- A public network. We have no such run for the current target.
- An independent audit. None comes with this version. The [review pack](review/README.md) describes an older commit and lists its known gaps.
