# Roadmap

Noctium is a language and a compiler for contracts on Midnight, written in Lean. The target is Midnight Ledger 10.1.0.0-rc.2 with ZKIR 4.0.0-rc.2. This page lists goals, not promises.

## Works today

Each local network on this page runs ledger 10.1.0.0-rc.0, not the target. None is a public network.

- **Compile.** A contract becomes a circuit (ZKIR) and a ledger plan (Impact). [Compiler stages](compiler.md#the-stages). Limit: no proof covers the whole compiler.
- **Prove a rule.** You can prove a rule about the contract as you wrote it, like [a token rule](guide/proof.md). Limit: such a proof alone says nothing about the compiled file.
- **Compare a circuit with its contract.** For every block second, [`iff_source_at`](../proofs/EffectCallTime.lean) says a circuit passing `checkAt` accepts the same calls with the same results as the typed contract. The [whole-call check](../scripts/proofs/entry-verdicts.sh) accepted 26 of 58 example operations, including both Ballot and both Escrow circuits. Limit: it holds in our model of Midnight, for a [listed set of operations](compatibility/compositions.md#state-effects).
- **Test.** The [test command](guide/testing.md) runs your calls through the circuit, then changes values as a dishonest caller could. It names the rule that refused a call. The report lists rules that no test reached. You can test [a vault and its token in one transaction](guide/pairs.md). Limit: this is a sample, not a proof. The pair test uses no proof and no node, and one contract calls one other.
- **Write `==`, `!=` and `-`.** There is [one way](language/expressions.md) to write equals, not equal and minus. The message for the old `eq(a, b)` or `sub(a, b)` names the new form. Limit: a sum is still `add(a, b)`.
- **Use one app on Node and in Chrome.** A generated app called a contract on a local network. After a lost answer or a restart it found its call again, and it stored the private change of the first call once. Our Rust host did the same with the same contract ([one run](compatibility/host-results.md)). Limit: Rust does not run the generated app. The contract is small and has no map.
- **Run and upgrade.** You can [deploy, call and read](guide/localnet.md) a contract on a local network, and [upgrade](designs/change-live-contract.md) it. The upgrade first names each input and answer that changes for your callers. Limit: no real upgrade has shown that warning yet.
- **Ask for two codes.** The [two-code release](../examples/TwoPersonBlind/CLAIM.md) opens only after two different codes, by a proof in our model. The maintainer accepted its whole claim page, but not the formal text of the rules. On a local node it opened after the second code, in both orders ([record](development/release-trace.json)). Limit: no wrong code reached the node.
- **Read the compiler.** The part that reads your contract is divided [by subject](../Noctium/Frontend/Core/README.md) into files of less than 700 lines. Limit: no proof says that it understands your text as you meant it.
- **Repeat on GitHub's machines.** The build passed there on [Linux](development/long-checks.md). So did all eight parts of the check of the emergency stop, with twelve real proofs (commit b177b934d, run 52695111522). The [emergency stop](development/stop-trace.json) and the [two-code release](development/release-trace.json) were also installed and called there on a local network (commit dd425aef6, runs 52847825499 and 52847829700). Limit: these runs show that it worked once, and nothing about other calls.

## The emergency stop

[EitherKey](guide/emergency-stop.md) is a demonstration, checked from its rules to a local network. Either of two recovery codes stops it once. AI drafted the rules and wrote the contract. The maintainer accepted the rules afterwards, on the same day.

- **Proved.** Lean's kernel, the part that accepts or refuses proofs, confirms the rules for the exact circuit file, in our model. It also confirms that the ledger plan file is the one for this contract, field by field.
- **Compared.** A successful stop has the same public reads and instructions for either code. Four wrong versions are refused, each for the expected reason.
- **Tested.** Midnight's circuit checks and our model gave the same answer on 5,329 changed values. On a local network each code stopped a fresh contract, and a second stop was refused.
- **Repaired.** Our first Lean statement of the rules was weaker than the accepted words. Three wrong contracts that satisfied it now fail (issue 2751). Limit: the statement alone still accepts our circuit file for [a changed contract with an extra public write](../examples/README.md#the-rules-of-eitherkey). A separate comparison refuses that pair.

This says nothing about another contract or a public network.

## Outstanding

- The comparison runs separately from the compiler, and Lean's kernel confirms it for [five of the accepted operations](compatibility/whole-call-entries.md#what-a-pass-means). For the other 21 a compiled Lean program gives the answer. The main gaps are text, Poseidon hashes, coins, Merkle trees and byte strings of lengths other than 32.
- Some examples have no theorem about everything that a new contract stores. A [check](../scripts/check-first-states.py) names each of them with the reason.
- The [model of the ledger](trust.md#our-models-of-midnight) lacks gas and the stack limit. No proof says that our model of a circuit row equals Midnight's circuit.
- The [general privacy rule](../Noctium/Verification.lean) leaves out which data a call reads. Only the emergency stop and the [private claim](development/private-claim-native-privacy-proofs.md) have a proof that includes it. That a proof or a commitment hides a secret is [trust in Midnight](trust.md#midnight-and-the-host).
- None of our [220 requirements](compatibility/native-220.md) has accepted evidence for the target.
- The app on Node and in Chrome makes a second call. No check [counts its private updates](compatibility/host-results.md#without-a-check), or names the package files that each host loaded.
- The target is a release candidate, not a final version. There is no independent audit.

## Where Compact is better today

The most common need of a contract comes first. Compact means 0.38.0.

| You want to | Compact | Noctium today |
| --- | --- | --- |
| Call and read a contract from an app | The compiler writes a JavaScript client. It reads and lists maps, sets and lists. | The [generated client](../sdk/typescript/README.md#read-a-serialized-ledger-snapshot) reads maps, sets and lists from a serialized snapshot. The caller checks the source and finality of the snapshot. |
| Install it and reach a public network | Midnight publishes an installer, and names an older Compact version for its public networks. | You build it yourself. |
| Store text from a caller | In a field, a map or a list. | `noctium test` replays accepted and refused calls with text in a cell or a `tree` under `Bytes32` keys. The [generated client](../sdk/typescript/test/collection-client.mjs) reads and lists text from a snapshot. Local commands accept these inputs. A finalized run and list storage are still open. |
| Ask the wallet for a value | A typed callback. It also gets the public and private state. | The generated client and the [disposable local network](guide/localnet.md) support typed callbacks. The local network callback receives the arguments without a live wallet or ledger snapshot. |
| Test several wallets with real proofs | Midnight's tutorials do this on a local network. | [One test](guide/localnet.md) switches private wallets on one contract. The development wallet pays the fees. The two-owner case has offline proofs only so far. |
| Format, debug and update source | A formatter, a source map and a version updater. | None of the three. Errors name the file and the line. |

The [side-by-side comparison](compatibility/compact-side-by-side.md) lists circuit rows, size classes, compile times and source lines for each contract. For example, `Vault.withdraw` uses 75 rows in Compact and 72 in Noctium. Both have size class 9.

## Next

The compiler comes first. We measure on five contracts that developers write first: a token, an owner contract, a vault, an escrow and a vote. Their nine operations and [Pausable](../tests/compact/usual/Pausable/Contract.lean) make eleven. Pausable returns a balance and emits a pause event in separate calls. The owner is known by a secret and its hash. Midnight's own page on contract security says not to check a caller with `ownPublicKey()`. The work has four phases, in this order.

1. **As in Compact.**
   - You can: write each check once. One `assert` protects the lines below it. The test run says for each operation "compared", or why not.
   - Ends when: three contracts written this way pass the test run. The circuit refuses a call that breaks a check, and you see the text of the `assert`. No refusal comes without a reason.
   - All three pass `noctium test` with each check written once. [Token](../examples/Token/Tests.lean) passes 2 tests, [Owned](../examples/Owned/Tests.lean) passes 8 and [Vault](../examples/Vault/Tests.lean) passes 6. With 20 in the account, Vault refuses 21 with `insufficient balance`, keeps both balances and the total, then accepts 20.
2. **Equivalent to Compact.**
   - You can: read in one table what each of the five contracts shares with its Compact version. The same calls are accepted and refused, with the same results, stored state, public reads and writes, and events. Each difference on purpose has its reason. Size, compile time, lines and messages stand beside it, each with a limit.
   - Ends when: all five agree on calls chosen by fixed rules, and the check finds every difference that we plant. Each operation also runs once on a local network, with a real proof.
   - The [comparison](compatibility/compact-side-by-side.md#the-entries) covers 2,352 calls per side in the checker. It reports “same results, ledger” for all eleven operations: a local node judged 13 of our calls, and Compact's JavaScript gave [the same public results](compatibility/compact-side-by-side.md#on-a-ledger).
   - Limit: these are tests, not a proof about Compact. Noctium's slower compile stays a named weakness, also inside its limit of 1.2 seconds. The table will say "same results, ledger", because the local network runs an older ledger. We write "equivalent" only after the same run on the target ledger. Midnight has published no node with it.
3. **Better than Compact.**
   - You can: see for each contract what Compact does not give. The circuit is compared with the contract. A proved rule speaks about the inputs of a call. Tests try dishonest values. The report names each `assert` that you could remove without a test or a rule noticing.
   - Ends when: all eleven operations are compared, and all five contracts have such a rule.
   - The [whole-call check](../scripts/proofs/entry-verdicts.sh) compares all nine operations of the five contracts. [`#compare_circuits`](compatibility/whole-call-entries.md#what-a-pass-means) also accepts `Pausable.balanceOf` and `Pausable.pause`, bringing the count to 11 of 11. Deadline checks assume the ledger supplies the block time in query slot 2.
   - All five contracts have source rules about call inputs. [Token](../examples/Token/Rules.lean), [Owned](../examples/Owned/Proof.lean) and [Vault](../examples/Vault/Proof.lean) specify when calls succeed and how balances change. [Escrow](../examples/Escrow/Proof.lean) and [Ballot](../examples/Ballot/Proof.lean) prove what a successful call requires and records.
4. **Around the language.**
   - You can: call a contract from an application, and reuse a contract with its rules and tests.
   - Ends when (proposed): on a local network the generated client calls each of the five contracts and reads its map. A second package uses the token at a fixed version, and a change in the token is noticed.
   - The [client suite](development/long-checks.md#the-record-of-client-network) covers all five contracts. Its offline checks give no evidence of network finality. A [second project](../examples/Token/README.md) checks a rule against a pinned Token proof.

Phases 3 and 4 get their details when the phase before ends. Coins, and a vault that calls its token, are outside phases 1 to 3.

## Not planned

- A proof of Midnight's circuits, proof system or ledger.
- Support for every Midnight version.
- Proofs for every ledger operation.
- Swift, Kotlin, C and C++ hosts. They are [paused](development/paused-hosts.md).
- A deployment on a public network.
