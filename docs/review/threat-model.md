# Threat model

This model covers the operations in [scope](scope.md#operations-with-evidence) on an isolated development ledger. It records what the current design relies on. A reviewer should challenge the boundaries as well as the code.

## Assets

| Asset | Harm if lost |
| --- | --- |
| Contract owner and maintenance keys | Unauthorized calls, verifier replacement or a permanent lock |
| Wallet keys and DUST | Unauthorized spending or inability to submit |
| Private witnesses, openings and seeds | Disclosure of amounts, recipients or credentials |
| Private state and attempt journals | Lost, repeated or misattributed private updates |
| Ledger state and supply | Incorrect balances, replay or partial effects |
| Source, policy, artifacts and verifier keys | A valid proof of the wrong statement |
| Evidence and trusted digests | A false claim of checked behavior |

## Adversaries

| Adversary | Assumed ability |
| --- | --- |
| Contract caller | Chooses inputs, witnesses, order, retries and stale state |
| Malicious prover | Supplies any assignment and public transcript. Must not satisfy a false statement. |
| Chain observer | Reads transactions, public state, events, fees and timing |
| Peer in a composed call | Sees its preview or offer, withholds, replays or changes fragments |
| Remote proof service | Reads all submitted witness material and may withhold or alter a reply |
| Node or network provider | Withholds, reorders or falsifies history, finality or receipts |
| Web page, worker or dependency code | Runs in or beside the JavaScript host and may alter messages |
| Local storage attacker | Reads, deletes, restores or edits journals and artifacts |
| Build or dependency attacker | Changes toolchains, packages, generated files or parameters |

An attacker who controls the owner's process, the operating system or the Lean elaboration environment is outside the current protections. [Lean source is executable development input](../../SECURITY.md).

## Trust boundaries

| Boundary | What it relies on | What is checked | Open exposure |
| --- | --- | --- | --- |
| **Owner key** | The host keeps the key secret and signs the intended operation. The [Node driver](../../sdk/node/README.md#submit-and-recover-a-staged-maintenance-transaction) receives signed bytes and no key. | The ledger checks the maintenance signature and counter. | One key controls maintenance in the retained flows. An authority holder can [rotate the key](../development/second-authority-rotation.md) before loss. The guides describe no recovery after loss, or after a [lock](../development/staged-verifier-upgrade.md) sets an empty committee. |
| **Wallet** | The wallet selects funds, signs and pays DUST for the frozen intent. | Binding and transaction identity are checked against the attempt. | Funding metadata and DUST spends are visible and lie outside the observers. |
| **Attempt journal and private store** | Storage is durable, exclusive and honest. The [private-state contract](../designs/private-state-lifecycle.md) requires an atomic compare-and-swap. | Revisions, digests and attempt identities reject stale or conflicting writes. | Digests do not detect an attacker able to replace both journal and digest, or roll back all storage. |
| **Native processor** | The Rust ZKIR and Impact implementations match the Lean models. | Selected cases compare native and Lean results. | No general refinement theorem. Native point construction matches the model on 14 tested coordinate pairs. No proof covers the other pairs. See the [coordinate question](specification-questions.md#1-jubjub-coordinate-admission). |
| **Prover** | The proof system is sound, parameters have the stated origin and hashes agree with the model. | Verification, statement binding and changed-input controls | A [remote prover](../development/native-proof-api.md) learns witnesses. Lean does not prove zero knowledge of proof bytes. |
| **Ledger node** | A loopback node reports honest canonical history and finality. | Genesis, runtime version, inclusion, transaction identity and state digests | The [native client](../development/native-client.md#host-boundaries-and-recovery) has no light client. A dishonest node can mislead it. |
| **Ledger** | A transaction's contract effects commit atomically. | Funded examples and rejection cases | [Composed-call theorems](../development/composition-evidence.md) model this rule. |
| **JavaScript host** | The page, worker, package and WASM bytes are trusted. Private values are available in memory. | Package identity, target, messages, leases and receipts | Script injection, a compromised dependency or a hostile extension can read or change values before the native checks. |
| **Build chain** | Lean, Rust, Node, dependencies, public parameters and trusted digests arrive unmodified. | Pins, lockfiles, retained-byte certificates and same-host rebuilds | No independent second builder. One owner ran the only [two-machine comparison](../development/sdk-scalar-builders.md), on Ledger 9. A digest supplied beside the artifact authenticates neither. |

## Failure between ledger and private state

Ledger acceptance and a private-store write are separate operations. A crash between them leaves accepted ledger effects with an uncommitted private update. The client keeps the frozen attempt, checks the original transaction and retries the same private write. This design depends on retaining the journal and on the node's receipt. The [finality model](../../proofs/SDKFinality.lean) and [recovery model](../../proofs/SDKCommitRecovery.lean) cover the decisions, not disk durability or node honesty.

## Assumptions to test

| Assumption | Where it appears |
| --- | --- |
| Native Poseidon results equal the evaluator's results | `HashAgreement` in [NativeRelation.lean](../../Noctium/Verification/NativeRelation.lean) |
| Curve construction, multiplication, addition and hashing obey the stated laws | `OracleLaws` in [ConfidentialTokenMintVMReverse.lean](../../proofs/ConfidentialTokenMintVMReverse.lean) |
| Token scalar multiplication has no short period and matches the abstract group | `MintJubjubModel` in [ConfidentialTokenMintDecryption.lean](../../proofs/ConfidentialTokenMintDecryption.lean) |
| The host supplies the intended ledger context, communication commitment and binding input | [Native privacy scope](../development/private-claim-native-privacy-proofs.md) |
| Trusted source, model and artifact digests come from a separate authority | [Proof registration](../development/proof-registration.md) |
| SRS files are authentic | [Bundle and proof guides](../development/native-proof-api.md) |

## Privacy boundary

The [observer policy](../development/observer-policy.md#who-sees-each-result) defines each audience separately. Equal observations for one audience imply nothing about another. The mint's public supply change reveals its amount. Raw refusal messages can distinguish private recipients, as the [refusal example](../../proofs/ConfidentialTokenMintRefusalObserver.lean) shows, so a host must not publish them as if they matched the reduced refusal view.
