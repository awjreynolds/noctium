# Checking ConfidentialToken.mint

Run the local check from the repository root with the pinned Lean toolchain and Python 3.

```sh
scripts/proofs/replay-confidential-token-mint.sh
```

The script rebuilds the example and proofs in a temporary import tree, ahead of cached proof modules. Each Lean process checks one module. The [replay driver](../../scripts/proofs/ConfidentialTokenMintReplay.lean) checks transitive theorem dependencies in the imported mint proof modules against propext, Classical.choice and Quot.sound. The compiler emits ledger and witness files for all sixteen entrypoints. The [host checker](../../scripts/proofs/check-confidential-token-mint.py) pins seven files by SHA-256, checks the selected manifest entry and compares the witness relation and embedded binding. Altering any file or substituting the control file for the witness fails. File identity relies on the host, filesystem and digest implementation.

## Source result

[Operation](../../proofs/ConfidentialTokenMintOperation.lean) starts from a successful run of the actual second entrypoint. The [guarded split](../../proofs/ConfidentialTokenMintGuarded.lean) checks its name and preserves prefix errors. The compiler exposes the checked creditPending circuit for kernel reduction. No intermediate balance, successful subcall or circuit output appears as an assumption in mint_operation_success.

The source uses the native field modulus, a canonical UInt128 supply, a recipient binding and an amount binding. Successful evaluation bounds the amount and the sum. The proof derives the registered key and prior ciphertext from the ledger, follows the same random scalar through both ciphertext components and identifies the pending write. Other accounts retain their entries. The evaluator clears transaction-local unshielded queues before running effects.

For mint_recipient_credit, assume the registered key encodes the recipient secret, the old pending ciphertext decrypts to an amount covered by the entering supply, and the successful curve oracles obey the [group model](../../proofs/ConfidentialTokenMintDecryption.lean). The new pending ciphertext decrypts to the encoding of the old amount plus the supply increase. The decoded amount is unique within UInt128. This gives no discrete logarithm algorithm. The [integer witness](../../proofs/ConfidentialTokenMintWitness.lean) runs a concrete example from 21 to 22 with supply reaching the UInt128 limit. The toy oracles demonstrate consistent premises only.

[History](../../proofs/ConfidentialTokenMintHistory.lean) assumes existing map roots with optional list and counter entries. Missing children default independently to an empty list and zero. The mint prepends the three circuit memo outputs and advances the counter by one. Old memo payloads receive no validation. [Examples](../../proofs/ConfidentialTokenMintHistoryExamples.lean) include a retained malformed payload, stale epoch and counter overflow. The [supply observer](../../proofs/ConfidentialTokenMintObserver.lean) recovers the amount by subtraction given two consecutive supply readings around one successful mint. This benchmark has no mint authority check.

## Native result

The [relation decoder](../../proofs/ConfidentialTokenMintRelation.lean) checks 317 typed instructions. The [Impact decoder](../../proofs/ConfidentialTokenMintImpactPlan.lean) checks 60 scheduled operations, 15 reads, nine guards and two call inputs. These checks cover specific projections. The host pins the complete files, including state and constructor metadata.

[Native meaning](../../proofs/ConfidentialTokenMintNativeMeaning.lean) models arbitrary assignments with explicit hash and curve oracles. The public tape ends with the old supply. The last six of 75 padded Impact groups encode the supply operations. [Supply equivalence](../../proofs/ConfidentialTokenMintNativeBridge.lean) relates source suffix success to existence of a satisfying assignment for 15 selected rows and an aligned VM trace for the last six operations. The checks reject a widened result, changed slot and altered amount reference.

[The exact layout theorem](../../proofs/ConfidentialTokenMintLayout.lean) joins the checked sections into one ordered program. [Read binding](../../proofs/ConfidentialTokenMintNativeReads.lean) checks the twelve state declarations and reconstructs the typed environment from three call fields and nineteen public fields. The [source input proof](../../proofs/ConfidentialTokenMintSourceInputs.lean) separately reconstructs the nine permitted source bindings, including the 32 private bytes.

[Native soundness](../../proofs/ConfidentialTokenMintSoundness.lean) starts with any satisfying assignment for the checked mint bytes. Under the shared evaluation oracles, matching initialized cell, recipient key, prior pending record, optional history, incremented epoch, available memo capacity and entering supply, the source call succeeds. The proof identifies the seven returned fields, new pending ciphertext, prepended memo, new counter, exact supply and unaffected accounts. It derives the successful circuit and guarded prefix. [Native balance](../../proofs/ConfidentialTokenMintNativeBalance.lean) adds the group assumptions to interpret the pending ciphertext. The model relies on field and point interpretation, hash semantics and the supplied call and read data.

[Transcript agreement](../../proofs/ConfidentialTokenMintTranscript.lean) compares the entire padded public statement with the evaluated Impact schedule. The source computes prior list and epoch presence from the state. Its success theorem does not authenticate those two flags on the native tape. An incorrect pair of matching epoch claims passes the assignment and transcript checks, then fails against the entering ledger in the [ledger controls](../../proofs/ConfidentialTokenMintLedgerControls.lean).

[Kernel replay](../../proofs/ConfidentialTokenMintReplayWitness.lean) constructs and checks complete assignments for four history cases using the deterministic example oracles. Each reaches the UInt128 limit. The kernel reduces all 317 constraints and checks the projected successor and fifteen reads. The four combinations of missing or present history entries use 55, 56, 59 or 60 active plan operations. Macro expansion and inactive padding yield 75 public groups in each case. The [machine](../../proofs/ConfidentialTokenMintImpactMachine.lean) starts from the encoded source ledger and omits gas, caching and serialization.

General source-to-native witness construction, arbitrary ledger execution, agreement with the upstream processor, production cryptography, proof verification and settlement require separate evidence. The emitted manifest marks this build as non-deployable. See [native integration](confidential-token.md) for runtime tests and their distinct setup.
