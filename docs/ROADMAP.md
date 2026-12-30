# Roadmap

Noctium is a language and a compiler for contracts on Midnight, written in Lean. The target is Midnight Ledger 10.1.0.0-rc.2 with ZKIR 4.0.0-rc.2. This page lists goals, not promises.

## Works today

- **Compile.** A contract becomes a circuit (ZKIR) and a ledger plan (Impact). [Compiler stages](compiler.md#the-stages). Limit: no proof covers the whole compiler.
- **Prove a rule.** You can prove a rule about the contract as you wrote it, like [a token rule](guide/proof.md). Limit: such a proof alone says nothing about the compiled file.
- **Compare a circuit with its contract.** When this check passes for a circuit file, [a theorem](compiler.md#the-main-theorem) says that file and contract accept the same calls with the same results. It passed for [20 of 52 example operations](compatibility/whole-call-entries.md). Limit: it holds in our model of Midnight, for a [listed set of operations](compatibility/compositions.md#state-effects).
- **Test.** The [test command](guide/testing.md) runs your calls through the circuit, then changes values as a dishonest caller could. Limit: this is a sample, not a proof.
- **Run and upgrade.** You can [deploy, call and read](guide/localnet.md) a contract on a local network, and [upgrade](designs/change-live-contract.md) it. The upgrade first names each input and answer that changes for your callers. Limit: the local node runs ledger 10.1.0.0-rc.0, not the target. No real upgrade has shown that warning yet.
- **Repeat on Linux.** The build passed on [GitHub's machines](development/long-checks.md). So did all eight parts of the check of the emergency stop, with twelve real proofs, in 29 minutes on a machine with nothing on it: commit b177b934d, run 52695111522. Limit: this repeats the proofs. It installs no contract and sends nothing to a network.

## The emergency stop

[EitherKey](guide/emergency-stop.md) is a demonstration, checked from its rules to a local network. Either of two recovery codes stops it once. AI drafted the rules and wrote the contract. The maintainer accepted the rules afterwards, on the same day.

- **Proved.** Lean's kernel, the part that accepts or refuses proofs, confirms the rules for the exact circuit file, in our model. It also confirms that the ledger plan file is the one for this contract, field by field.
- **Compared.** A successful stop has the same public reads and instructions for either code. Four wrong versions are refused, each for the expected reason.
- **Tested.** Midnight's circuit checks and our model gave the same answer on 5,329 changed values. On a local network each code stopped a fresh contract, and a second stop was refused.
- **Repaired.** Our first Lean statement of the rules was weaker than the accepted words. Three wrong contracts that satisfied it now fail (issue 2751). Limit: the statement alone still accepts our circuit file for [a changed contract with an extra public write](../examples/README.md#the-rules-of-eitherkey). A separate comparison refuses that pair.

This says nothing about another contract or a public network.

## Outstanding

- The comparison runs separately from the compiler, and Lean's kernel confirms it for only three operations. Its main gaps are text, Poseidon hashes, coins, Merkle trees and byte strings of lengths other than 32.
- Some examples have no theorem about everything that a new contract stores. A [check](../scripts/check-first-states.py) names each of them with the reason.
- The [model of the ledger](trust.md#our-models-of-midnight) lacks gas and the stack limit. No proof says that our model of a circuit row equals Midnight's circuit.
- The [general privacy rule](../Noctium/Verification.lean) leaves out which data a call reads. Only the emergency stop and the [private claim](development/private-claim-native-privacy-proofs.md) have a proof that includes it. That a proof or a commitment hides a secret is [trust in Midnight](trust.md#midnight-and-the-host).
- None of our [220 requirements](compatibility/native-220.md) has accepted evidence for the target. [No result](compatibility/host-evidence.md) of the Rust, Node and Chrome hosts belongs to the present build.
- The target is a release candidate, not a final version. There is no independent audit.

## Next

In this order:

1. **A front end that people can read.** We finish the division of the [largest compiler file](../Noctium/Frontend/Core.lean). Each step must leave every compiled file unchanged.
2. **Better tests.** You see which rule failed, and you can test a vault together with its token in one transaction.
3. **A second contract: a release that needs two codes.** One code alone must never open it. The maintainer accepted the rules. The contract and its proof are in the repository. On a local node it was installed twice, once for each order of the codes. It was released after the second code, not after the first. Wrong, used and late calls were refused ([record](development/release-trace.json)). Limit: that node runs ledger 10.1.0.0-rc.0, not the target. Open: [what we claim](../examples/TwoPersonBlind/CLAIM.md) does not name this run yet.
4. **One way to write equals and minus.** Today a contract says `eq(a, b)` where a test says `a == b`.
5. **One app on Rust, Node and Chrome.** It must recover after a lost answer or a restart, and store each private change once.

## Not planned

- A proof of Midnight's circuits, proof system or ledger.
- Support for every Midnight version.
- Proofs for every ledger operation.
- Swift, Kotlin, C and C++ hosts. They are [paused](development/paused-hosts.md).
- A deployment on a public network.
