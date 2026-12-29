# Roadmap

The target is Midnight Ledger 10.1.0.0-rc.2 with ZKIR 4.0.0-rc.2. This page says what works, what is open and what comes next. It lists goals, not promises, and gives no dates.

## Works today

Each line names its evidence and its limit.

- **Compile.** A contract written in Lean becomes a circuit (ZKIR) and a ledger plan (Impact). [Compiler stages](compiler.md#the-stages). Limit: no proof covers the whole compiler.
- **Prove.** You can prove a rule about the source of a contract. [A token rule](guide/proof.md) and [an ownership rule](../examples/Owned/Proof.lean). Limit: the proof covers the source, not the circuit.
- **Compare.** The [replay](../scripts/proofs/EffectCallReplay.lean) compares 33 compiled entrypoints with their typed contracts. A theorem says what a pass means. [The main theorem](compiler.md#the-main-theorem). Limit: it holds under stated assumptions and for a [listed set of operations](compatibility/compositions.md#state-effects). Two of the 33 pass only a weaker check whose theorem has one more assumption.
- **Test.** The test command replays calls through the compiled circuit and tries changed values. [Tests](guide/testing.md). Limit: this is a sample and makes no proof.
- **Run.** The Rust client can deploy, call and read on a local network. [Local run](guide/localnet.md). One recorded run also [replaced the verifier key of one operation](development/staged-verifier-upgrade.md). Limit: the local node uses ledger 10.1.0.0-rc.0, not the target version. The record of the replacement names no ledger version.

## Outstanding

- The comparison of source and circuit runs by script, not inside the compiler. It runs as a compiled Lean program. [Lean's kernel](trust.md#in-lean), the part that accepts or refuses proofs, does not confirm its result.
- The comparison does not cover all [example calls](../examples/README.md). [Limits](compatibility/compositions.md#state-effects) include Poseidon hashes, Merkle tree operations, receiving, claiming, sending or minting coins, and byte strings of lengths other than 32. We have no counted table yet.
- The [model of the ledger](trust.md#our-models-of-midnight) lacks gas and the stack limit.
- No proof says that our model of a circuit row equals Midnight's circuit. [What the tests compare](trust.md#our-models-of-midnight)
- The general [privacy rule](../Noctium/Verification.lean) compares results and state. It does not compare which data a call reads, so it does not cover everything that the public record shows. One contract, the private claim, has a [separate proof](development/private-claim-native-privacy-proofs.md) that includes ledger reads for successful calls under the stated assumptions. That a proof or a commitment hides a secret is [trust in Midnight](trust.md#midnight-and-the-host).
- No proof covers the first state on the ledger or the installed key. We check both by reading them back in deployment tests.
- Our [list of requirements](compatibility/native-220.md) shows which ones have accepted evidence for the target. Much evidence for the hosts [must be collected again](development/typescript-sdk-replay.md#runs-not-repeated-on-the-current-build).
- The target is a release candidate, not a final version.
- There is no independent audit.

## Next

We have one goal for about one month: one small private contract, from rules that a person writes first to a finalized transaction on a local network.

The contract is an emergency stop with two recovery codes. For a successful call, the public reads and ledger instructions must not depend on which code was used.

1. A person fixes the rules before an AI writes the contract.
2. The comparison of source and circuit becomes a theorem that Lean's kernel confirms.
3. Four variants that cheat must each be refused for the right reason. One of them leaks only through the data that it reads.
4. A test gives hostile values to Midnight's constraints for this one circuit.
5. The deployed key and the first state match the file that was proved. We read them back for this.

We stop if the kernel cannot confirm the comparison in reasonable time and memory. We also stop if we cannot match the deployed key and state with the proved file.

Two smaller goals run beside it:

- Finish the division of the compiler into parts that a person can read. We stop a step that changes what the compiler writes.
- Keep these pages and their evidence current. We take back a claim when its evidence cannot be repeated.

## After that, undecided

- A second private contract, which releases one value on purpose.
- Poseidon hashes inside the comparison.
- The comparison inside the compiler, with a reason for each refusal.

## Not planned

- A proof of Midnight's circuits, proof system or ledger.
- Support for every Midnight version.
- Proofs for every ledger operation.
- Swift, Kotlin, C and C++ hosts. They are [paused](development/paused-hosts.md).
- A deployment on a public network.
