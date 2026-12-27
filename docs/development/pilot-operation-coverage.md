# Pilot operation coverage

This page lists, for each pilot operation, the theorem that relates its Lean
source to its emitted native files. It supports
[#96](https://github.com/awjreynolds/noctium/issues/96) and does not close it.

- **Native to source.** A satisfying circuit assignment whose ledger
  instructions run implies the source transition.
- **Source to native.** A successful source call has such an assignment.

"Checked bytes" means that the theorem applies to files that pass an executable
check. The table under each heading names the check's scope. Every direction also
relies on the [shared assumptions](#shared-assumptions).

## Operations

| Operation | Native to source | Source to native | Premises beyond checked bytes |
| --- | --- | --- | --- |
| `PrivateClaim.claim` | [`concrete_preservation`](../../proofs/PrivateClaimArtifacts.lean) | [`concrete_complete`](../../proofs/PrivateClaimArtifacts.lean) | `Certified`: the four files decode to the reference programs, and their bytes and build identity equal those of an external build authority. The circuit hash agrees with the source hash. Source to native also needs canonical inputs, the four membership hash equations, the configured root and campaign, and an unused nullifier. |
| `EligibilityRegistry.authorize` | [`soundness`](../../proofs/EligibilityRegistryOperation.lean) | [`completeness`](../../proofs/EligibilityRegistryOperation.lean) | The two hashes agree. |
| `EscrowVault.release` | [`EscrowVaultOperation.preservation`](../../proofs/EscrowVaultOperation.lean) | Same theorem | None for the circuit and payout. These relate the files to an explicit payout predicate. The source is related in the pair theorems below. |
| Registry and escrow pair | [`native_successors`, `atomic_pair`](../../proofs/EligibilityEscrowPair.lean) | [`verified_iff`, `funded_iff`](../../proofs/EligibilityEscrowPair.lean) | The two hash functions agree. The vault starts with zero credit and a zero payee and holds between 1 and 2^64 - 1. |
| Token `mint` | [`mint_preservation`](../../proofs/ConfidentialTokenMintPreservation.lean) | [`mint_preservation`](../../proofs/ConfidentialTokenMintPreservation.lean) | A well-formed credit history, room in the memo list, a supply within UInt128, an entering ledger that encodes, two curve coordinate laws, and witness wires that equal the entering ledger. |
| Token `registerWithKey` | [`iff_source`](../../proofs/ConfidentialTokenRegisterNative.lean) | Same theorem | The token premises below. |
| Token `sweep` | [`iff_source`](../../proofs/ConfidentialTokenSweepNative.lean) | Same theorem | The token premises below. |
| Token `transfer` | [`iff_source`](../../proofs/ConfidentialTokenTransferNative.lean) | Same theorem | The token premises below. |
| Token `_move` | [`iff_source`](../../proofs/ConfidentialTokenMoveNative.lean) | Same theorem | The token premises below. |
| Token `burn` | [`iff_source`](../../proofs/ConfidentialTokenBurnNative.lean) | Same theorem | The token premises below. |
| Token `clearMemos` | [`iff_source`](../../proofs/ConfidentialTokenClearMemosNative.lean) | Same theorem | The token premises below. |
| Token `approve` | [`iff_source`](../../proofs/ConfidentialTokenApproveNative.lean) | Same theorem | The token premises below. |
| Token `transferFrom` | [`iff_source`](../../proofs/ConfidentialTokenTransferFromNative.lean) | Same theorem | The token premises below. |
| Token `burnFrom` | [`iff_source`](../../proofs/ConfidentialTokenBurnFromNative.lean) | Same theorem | The token premises below. |
| Token `totalSupply`, `isRegistered`, `balanceOf`, `pendingOf`, `computeAccountId`, `allowance` | [One instance each](../../proofs/ConfidentialTokenReadsNative.lean) | Same theorem | The token premises below. |

The token premises are that the entering ledger encodes to 12 slots, the context
uses the Midnight field modulus, and decoding affine coordinates returns those
coordinates. Native to source needs only the first. The
[token page](confidential-token.md#token-call-equivalence) gives the statement and
the circuit size limits.

### Default artifacts of the claim and the registry

`compile --emit ledger` writes files that
[`ShippedCertificate.check`](../../Noctium/Verification/ShippedCertificate.lean)
accepts for `PrivateClaim.claim` and `EligibilityRegistry.authorize`.
[`tests/PilotCertificates.lean`](../../tests/PilotCertificates.lean) runs that check.
For those bytes, `checked_bytes_accepted_iff` gives one equivalence: the file
accepts a call exactly when the source call succeeds with the same ledger slots and
returned values. Its premises are agreement between the circuit hash and the source
hash, canonical inputs and an admitted ledger state. The file check is compiled Lean,
not a kernel reduction.

No certificate accepts `EscrowVault.release`, which stores Bytes32 and claims a
contract call. The payout theorems in the table cover it.

## What each statement leaves out

| Operation | Missing |
| --- | --- |
| `PrivateClaim.claim` | `concrete_complete` has a premise for each condition of an eligible claim. The equivalence over all inputs is the default-artifact statement below. No theorem gives the emitted hash instruction the meaning of the source hash. |
| `EligibilityRegistry.authorize` | In the operation theorems the registry state is one fixed three-cell form, and a compiled check compares the files with a reference. The kernel does not check the bytes. |
| `EscrowVault.release` | The ledger model runs the payout. The Bytes32 registry cell and the contract claim are read from fixed instruction groups. |
| Registry and escrow pair | The host is assumed to run both calls against one snapshot and to commit both or neither. |
| Token entrypoints | The plan's state, constructor and circuit sections are not decoded. `transferFrom` is within 1,192 bytes of the circuit limit. |
| Token `mint` | The generic check refuses root circuit inputs, so the witness wires need the extra premise. |

[Contract-call certificates](native-call-claims.md) cover a caller whose arguments
are private Native or UInt inputs and whose effects have no condition.
`EscrowVault.release` uses `require`, so that certificate refuses it.

## Accepted and refused calls

`tests/operation-sequences` runs each operation in Lean and in the pinned Rust
checker. `impact-traces.json` pins the ledger instructions of these calls. The
rows below `EscrowVault.release` come from one fixed run of 33 token calls in
[`token_traces.rs`](../../scripts/proofs/native/token_traces.rs):

| Operation | Accepted | Refused | Refused by |
| --- | --- | --- | --- |
| `PrivateClaim.claim` | Step 2, a claim | Step 5, a retry | Ledger, at instruction 16 |
| `ConfidentialToken.mint` | Step 1, a credit | Step 2, a repeated epoch | Circuit |
| `EligibilityRegistry.authorize` | Step 4, the payout | Step 2, a credential for another tag | Circuit |
| `EscrowVault.release` | Step 4, the payout | Step 5, a retry | Circuit |
| Token `registerWithKey`, `sweep`, `transfer`, `_move`, `burn`, `approve`, `transferFrom`, `burnFrom` | One call each | The same arguments on the ledger that the call left | Circuit |
| Token `clearMemos` | The current credit epoch | The next epoch | Circuit |
| Token `balanceOf`, `pendingOf` | An unknown account | A ledger that is not initialized | Circuit |
| Token `totalSupply`, `isRegistered`, `allowance`, `computeAccountId` | One call each | None | |

The last four have no `require` or circuit constraint in their source, and the run
checks that they are the only four. `allowance` can still fail on a ledger whose
stored coordinates are not a curve point. The run builds no such ledger.
`computeAccountId` publishes no ledger instructions, so its row pins an empty list.

The Lean plan evaluation and the Rust transcript have the same field elements in
every call, and the same reason for each refusal. This is a test of these calls. The
[sequence page](../../tests/operation-sequences/README.md#ledger-instructions) lists
its limits.

Some instructions have a condition, and a call publishes them only while it holds. A
condition is false in the refused `mint` and `transfer`, and in the accepted `_move`,
`approve`, `transferFrom`, `balanceOf`, `pendingOf` and `allowance`.

## Shared assumptions

- Source means the typed program after elaboration. No general theorem relates it to
  the text.
- The Lean relation for ZKIR rows and the Lean ledger machine match the pinned
  Rust packages. The traces above and the replays test this on fixed calls.
- The ledger machine has no gas, stack limit, storage limit or transcript segments.
- The executable checks run as compiled Lean unless the row says otherwise. The
  private claim's generated certificate is checked by the kernel.
- No theorem covers proof generation, the verifier key or finality.

## Unsupported and unproved combinations

The [composition inventory](../compatibility/compositions.md) lists every probed
combination. A refused one has the compiler's message, and
`tests/CompositionInventory.lean` derives that message again. Every operation with
an unproved combination belongs to one family in `openProofs`, with a reason and an
issue:

```sh
python3 scripts/query-capability.py composition effect.merkleTreeInsertHash
```

The whole-call check has no rule for `boolOr`, `boolXor` or `inv`. The compiled
source of the claim, the registry, the vault and every token entrypoint contains
none of the three.

## Still open in #96

- One statement for the composed pilot covers the registry and escrow pair only. No
  theorem joins the token or the private claim to another operation.
- The hash premises above are assumptions about the native implementation.
- Constructors, Merkle state, coin effects and token balances have no general rule.
- Probes use fixed shapes and lengths. Two different effects in one entrypoint are
  covered by theorem where the check accepts them, and are not probed.
