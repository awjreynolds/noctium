# Confidential-token integration

Results here that name Ledger 9 or ZKIR 3.2 come from
[an earlier target](../guide/README.md#the-target-profile). The commands use the current one.
Steps that run a ZKIR 3.2 tool or checker do not accept current output.

`examples/openzeppelin/ConfidentialToken.lean` adapts the registration, credit, sweep, transfer, burn, memo maintenance and query paths from OpenZeppelin's confidential fungible token at
revision `f85f1a23685c6bbedfc8c2589ae3aa128aff7c46`. Noctium compiles the source
directly to native ZKIR and ledger operations. This milestone covers sixteen
entrypoints from the sixteen-entrypoint reference workload.

`registerWithKey` proves the account ID is SHA-256 of the private account secret
and proves ownership of the nonidentity registered encryption key. It initializes
spendable and pending balances with the curve-identity encryption of zero.
`mint` adds encrypted value to pending funds, prepends an ECDH memo, advances the
recipient's credit counter and changes public supply in the same transaction.
`sweep` authenticates the wallet and merges pending funds into spendable funds.
`transfer` proves the sender's plaintext balance, debits spendable funds, and
credits the recipient's pending funds with a memo and counter update.
`burn` authenticates the sender, subtracts encrypted spendable funds and public
supply atomically, and preserves pending funds, memos and credit counters.
`_move` uses the same conserving debit/credit path and permits self-moves.
`transfer` retains its self-transfer rejection. `clearMemos` authenticates both
wallet secrets and checks the current credit epoch before resetting only the
caller's memo List. A stale epoch rejects clearing after a concurrent credit.
The views expose supply, registration, spendable/pending ciphertexts and account
ID computation. Missing ciphertext entries return curve-identity encrypted zero.
Ciphertext results use named typed point components; nominal composite ABI
layouts remain separate work. `approve` refunds the prior owner ciphertext,
proves the refunded spendable balance, then replaces the escrow with paired
owner/spender encryptions and an owner memo. `transferFrom` consumes the
spender-authenticated escrow and credits recipient pending funds. `burnFrom`
consumes escrow and subtracts public supply. Both refresh the owner memo and
advance the permanent owner/spender spend counter. `allowance` returns those encrypted
components, with identity/zero defaults for an absent owner or spender.

The [mint proof](mint-proof.md) gives the source assumptions and native verification boundary. Observing public supply immediately before and after one successful mint reveals the exact amount.

| State | Representation |
| --- | --- |
| encryptionKeys | Account ID to two Native key coordinates |
| balances, pending | Account ID to four Native ciphertext coordinates |
| memos | Account ID to a List of three-Native ECDH memo records |
| creditEpochs | Account ID to a native u64 Counter |
| escrow | Owner and spender IDs to two ciphertexts and an owner memo |
| escrowSpendEpochs | Owner and spender IDs to a permanent u64 Counter |
| name, symbol, decimals | Sealed constructor metadata |
| initialized | Public initialization precondition |
| totalSupply | Public UInt128 supply |

The source takes candidate IDs, points and ciphertext coordinates as circuit
inputs. It checks account IDs against private secrets, keys against registered
keys, and every candidate ciphertext against actual ordered ledger reads before
writing. A candidate input is not trusted state. The account ID is returned as
a typed Bytes32 result bound to the native output commitment.

A witness helper now returns a logical Bytes32 value directly, with
[focused source/host/native evidence](bytes32-witness-output.md). Approval's
grouped ciphertext result still uses a public account-ID candidate constrained
against the private secret. A separate focused fixture also returns Bytes32
with a UInt8 count in a checked record. General nominal result layouts remain
separate ABI work. The helper analyzer enforces a maximum expanded depth
of 256. Typed point candidates avoid unused parameters within this bound.

Private account and encryption secrets come from wallet-scoped native witness
reads. A typed callback supplies a UInt248 plaintext claim indexed by the sender's
ciphertext. The circuit checks the claim through ElGamal decryption. The host also
supplies a private seed for encryption and memos. The credit epoch is cast to a
Native/Field before hashing, matching the reference's explicit Field cast.
Derived random scalars must be nonzero. Production seed freshness and secrecy
remain wallet responsibilities.
The deterministic seeds in the native fixture are public test data.

The focused reference check compares Noctium's account ID and domain-prefixed ElGamal scalar with results from Compact Runtime 0.21.0 on OpenZeppelin's public `elgamal-ek-A` fixture. The same check compares the ECDH memo's two ephemeral coordinates and masked amount with OpenZeppelin's fixed ciphertext at the pinned revision. The Noctium case runs the generated ZKIR through Midnight's native checker. [Noctium fixture](../../runtime/tests/derived_crypto.rs) · [OpenZeppelin ElGamal test](https://github.com/OpenZeppelin/compact-contracts/blob/f85f1a23685c6bbedfc8c2589ae3aa128aff7c46/contracts/src/crypto/test/ElGamal.test.ts) · [OpenZeppelin memo vector](https://github.com/OpenZeppelin/compact-contracts/blob/f85f1a23685c6bbedfc8c2589ae3aa128aff7c46/contracts/src/crypto/test/EcdhMask.test.ts)

The native lifecycle case registers two wallets, mints to the first wallet's
pending pool, sweeps, transfers to the second wallet's pending pool, then burns
two from the sender. Alice ends with five spendable, Bob with five pending and
zero spendable, and public supply is ten. It checks
decrypted balances with independent group arithmetic, public supply, memo Lists
and credit counters, then rejects a valid re-randomized old-ciphertext candidate which preserves
plaintext but differs from the ledger record. The same ZKIR 3.2.1 native
sequence checks all five views, then self-moves one from Alice spendable to
Alice pending. Supply stays ten and Alice's credit epoch advances to two.
Clearing with epoch one rejects. Clearing with epoch two empties only Alice's
memo List and preserves the epoch and other ledger state. Self-transfer and
wrong-key clearing also reject. The expanded focused native case passes in 0.56 seconds.

The same native test now checks the mint epoch guard before the valid mint. It
runs the typed witness and native Impact check twice from the same registered
recipient pre-state, keeping recipient, public key, private amount, seed and
previous pending ciphertext fixed. Epoch zero rejects as stale, then epoch one
passes and retains the supply, pending credit, epoch and memo assertions.
Reproduce the focused test with:

```sh
cargo +1.100.0 test --manifest-path runtime/Cargo.toml --locked --offline \
  --test confidential_token \
  confidential_token_registration_pending_sweep_and_transfer_use_native_relations -- --exact
```

## Transfer and direct burn

Set `NOCTIUM_BURN_FROM_PROOF_SRS` to the K16 parameter file `bls_midnight_2p16`
and run `bash scripts/proofs/replay-confidential-token-transfer.sh` for a local
source and native replay. The script checks the theorem dependencies against
the standard Lean axiom list and emits all sixteen entrypoints. The native
supply getter proof reads the fresh files during elaboration. The Rust
driver embeds fixtures at compile time, so the replay builds the driver
beside the same fresh artifacts. All five histories share one test binary.
The script removes its temporary files on exit.

Pass `--compare` to emit the token a second time with
`--dedup-range-checks`. The replay requires byte equality across the
entire output directory before reusing the default checks. On the pinned
3.2.1 target all 53 files matched, including the direct burn circuit,
Impact plan, witness and witness control. This establishes artifact
identity for this build. No proving speedup follows from the comparison.

The [transfer theorem](../../proofs/ConfidentialTokenTransferOperation.lean)
starts from a successful source call. The sender's registered key matches
the circuit's derived key. The sender loses the amount the recipient gains
in pending funds, and public supply stays fixed. This requires the stated
Jubjub and coordinate laws, the entering account and ciphertext records,
matching input bindings, recipient key and prior plaintext, and UInt128
bounds on the initial sender balance and final recipient balance.
The [ledger proof](../../proofs/ConfidentialTokenTransferLedger.lean)
derives ordered traces through the memo and epoch effects. Exact memo and
epoch values also require the matching prior records and input bindings.

The [direct burn proof](../../proofs/ConfidentialTokenBurnOperation.lean)
relates the encrypted debit to the public supply decrease. Assume the stated
Jubjub model and field modulus, matching account and amount inputs, and a
canonical UInt128 supply cell. From a successful call the proof derives the
registered key, the old balance and the ciphertext written to the ledger.
The two decryptions equal generator multiples of the private UInt248
balance witness and the balance minus the burn amount. The public supply
falls by the same amount. A burn above the witness balance or above supply
has no successful successor. The [supply proof](../../proofs/ConfidentialTokenBurnSupply.lean)
also preserves other cells.

The [direct burn settlement proof](../../proofs/ConfidentialTokenBurnSettlement.lean)
checks 17 of 516 ZKIR rows and the last ten of 34 Impact operations on
fresh compiler output. The supply read precedes the encrypted balance
write. The supply write follows it. Given a successful source burn and
a valid 32-byte account, Lean builds the projected witness and operands
from the debit, starting supply and source ciphertext coordinates reduced
to field elements. The projected circuit and the typed operations agree
on all ten groups. The modeled machine replaces the account in slot one,
updates slot six, preserves the other slots and appends one supply read.
The proof starts at this boundary with an arbitrary balance map. It does
not establish the entering map, derive the coordinates from the native
curve rows or verify execution of the preceding 24 operations.

The [full operation proof](../../proofs/ConfidentialTokenBurnReads.lean)
adds the first 24 operations and all eight guards. For a canonical supply
and affordable debit, the modeled plan accepts exactly when both flags
hold, the key and four balance coordinates agree, and the entering slots
contain the expected initialization flag and both records. The source
theorem derives initialization from success and constructs the operands
under the stated key and balance encoding assumptions. It proves the
resulting machine state and ordered reads. It leaves the native curve rows
and the runtime's operand preparation outside the theorem.

The [read circuit proof](../../proofs/ConfidentialTokenBurnReadCircuit.lean)
checks 59 rows alongside the 17 settlement rows. One assignment supplies
both projections. The assertions force both flags to one and equate the
stored records with the supplied coordinates. Given agreement on the two
account limbs, the proof derives all 34 operation groups and the 15 public
inputs in order. A separate execution theorem reconstructs the operands
for a valid account and characterizes the required entering records. The
replay rejects 13 mutations of assertions, input order, guards and Impact rows.

The [program checker](../../proofs/ConfidentialTokenBurnProgram.lean)
decodes the fresh ZKIR and compares every operand in all 516 positions.
The replay checks each position occurs once in the reference and rejects
18 well-typed changes plus a reversed return, a missing row and a disabled
commitment. Reading the ordered byte names alone misses changes to their
width checks. The reference includes all 96 byte widths and packing rounds.

Given a satisfying assignment, the [checked burn proof](../../proofs/ConfidentialTokenBurnChecked.lean)
binds the public account limbs to the hash of the first private byte block.
The second block follows the secret domain label in the hash input. The
third precedes the debit label. The circuit rejects the identity point as
the key and zero as the randomizer. Under the Jubjub model, the registered
key matches the opening secret. The stored ciphertext and the replacement
decrypt to the private balance and its exact remainder. Supply falls by
the same debit. A [separate calculation](../../proofs/ConfidentialTokenBurnBalance.lean)
checks the point subtraction independently of the opening assertions.

The [Impact decoder](../../proofs/ConfidentialTokenBurnImpactBytes.lean)
checks the selected target, contract, entrypoint, circuit filename, caller
return, ten ordered read declarations, eight guards and 34 operations. The
replay rejects ten changes across those fields. Given both checked artifacts,
the machine theorem uses reconstructed operands and requires matching
entering records. The decoder leaves the constructor, state declarations
and embedded circuit body uninterpreted. The machine theorem starts with
a satisfying assignment. The source theorem below supplies one.

The [source encoder](../../proofs/ConfidentialTokenBurnSourceState.lean)
reuses the delegated burn snapshot and decodes the spendable map. Every
account must have a distinct 32-byte key and four canonical balance fields.
Seven negative examples include a malformed record under an unused key.
The [successor proof](../../proofs/ConfidentialTokenBurnSuccessor.lean)
starts with a successful source burn, matching inputs and an accepted
snapshot. Under the stated field and curve assumptions, the checked plan
runs with reconstructed source operands. The source changes only the
selected balance and total supply across the twelve slots. Other balance
entries keep their order. Re-encoding all twelve slots and matching the
modeled result succeeds exactly when all four output coordinates are below
the field modulus. This condition matters because the abstract curve API
returns natural numbers. Reducing an oversized value would hide an invalid
source record. This result does not construct a full circuit witness.

The [private input constructor](../../proofs/ConfidentialTokenBurnPrivateTape.lean)
fills 278 field wires from a 128-bit debit, three 32-byte blocks and a
248-bit balance. Direct burn places the seed before the balance and admits
balances wider than the public supply field. The proof covers 376 rows,
including 90 packing rounds, and preserves the public inputs. The
[debit constructor](../../proofs/ConfidentialTokenBurnDebitWitness.lean)
adds seven rows for the supply and both subtractions. The resulting 383
rows hold exactly when both the private balance and public supply cover
the debit. Natural subtraction alone truncates an overdraft to zero.
The field addition and width constraints exclude this case.

The [full constructor](../../proofs/ConfidentialTokenBurnCompleteWitness.lean)
adds seven caller rows, six hash derivation rows, 59 reads, 36 curve rows,
14 key and randomizer checks, and eleven final Impact and output rows.
The replay checks all 516 positions exactly once. The
[preparation function](../../proofs/ConfidentialTokenBurnPrepare.lean)
takes the private inputs and a supplied key and ciphertext. It checks three
32-byte hash answers, derives the registered key, rejects the identity key
and zero randomizer, then checks both the entering and resulting openings.
The opening hash puts its domain first. The debit hash puts its domain last.

For checked bytes and successful preparation, the constructed assignment
satisfies the decoded circuit with both ordered input tapes exactly when
the field modulus matches and the balance and supply cover the debit.
No prior satisfying assignment is required. The public tape assumes an
initialized contract and registered account. Preparation checks the supplied
record against the private inputs. Storage authentication is a separate
obligation.
The small additive group in the replay tests wiring and eight rejection
cases. The test makes no claim about native Jubjub arithmetic.

The [ledger constructor](../../proofs/ConfidentialTokenBurnLedgerWitness.lean)
takes a source ledger and private inputs. It derives the caller address,
looks up the registered key and ciphertext under the same address and
reads the supply from the encoded snapshot. Given successful preparation,
matching modulus and both debit bounds, one assignment satisfies the
checked circuit and runs the checked Impact plan. The synthetic replay
compares all twelve successor slots and ten reads, then rejects five
missing or mismatched records. If a successful source call with matching
account and amount writes the same two points, the source successor
re-encodes to the modeled result.

The [source-to-witness proof](../../proofs/ConfidentialTokenBurnSourceComplete.lean)
starts with a successful `burnEntry.run`, a source state accepted by the
snapshot encoder, and checked circuit and Impact bytes. It requires the
pinned field modulus and a coordinate decoder which returns the input
coordinates on success. Source evaluation checks the validity of each
returned point. Equality of abstract group elements alone would not imply
equality of the coordinates stored in the ledger.

The [input decoder](../../proofs/ConfidentialTokenBurnSourceInputs.lean)
recovers the debit, identity, opening secret, seed and balance from the
source environment. The [execution trace](../../proofs/ConfidentialTokenBurnSourceTrace.lean)
recovers all three hash answers and both ciphertext openings. The
[write proof](../../proofs/ConfidentialTokenBurnSourceExecution.lean)
identifies the exact two points written by the source. Successful witness
preparation, affordability and matching outputs now follow from the run.
For any starting assignment and prior read history, the constructed witness
satisfies all 516 rows and the modeled plan reaches the encoded source
successor with the same ten additional reads.

The [source history proof](../../proofs/ConfidentialTokenBurnSourceHistory.lean)
starts from one encodable ledger. Each successful source burn produces a
satisfying witness with the same account and amount in order. The decoded
plan threads the ledger and adds ten reads per call. Final supply plus all
source debits equals initial supply. A positive witness fails after any
number of further successful burns, including zero-value calls. This
excludes intervening mints and other writes. Zero-value witnesses have no
such replay guarantee.

The [reverse proof](../../proofs/ConfidentialTokenBurnReconstruct.lean)
starts with any satisfying assignment and an accepted plan on the same
encoded ledger. The [input proof](../../proofs/ConfidentialTokenBurnRecover.lean)
recovers all five private arguments without truncation. The
[admission proof](../../proofs/ConfidentialTokenBurnAdmission.lean)
recovers the caller and four entering coordinates. All ten arguments
pass the source preflight. The circuit fixes both domain-separated hashes,
16 curve results, both opening equalities and the written coordinates.

With checked artifacts, a decoded circuit, an encodable ledger and the
pinned field modulus, `Reconstruct.iff_prepared` gives an equivalence.
A satisfying assignment and accepted plan exist exactly when ledger
preparation succeeds with enough balance and supply for the same 98
private inputs, 15 public inputs and final machine. Neither a discrete
log assumption nor a group model enters this equivalence. The result does
not establish a unique assignment or Rust oracle correctness.

The [source soundness proof](../../proofs/ConfidentialTokenBurnSoundness.lean)
then runs the actual source entrypoint. For any satisfying assignment and
successful checked plan on an encoded snapshot, `native_to_source` derives
input validation, all five constraints, six outputs, fifteen effects and
the caller return. Both executions reach the same twelve encoded slots with
the same read prefix and ten new reads. The selected rows supply the local
coordinate equalities in this direction.

`iff_source` relates successful checked execution to source success on the
canonical ten arguments, with both tapes and the final machine fixed. The
source side requires a matching entering record. This equivalence assumes
checked bytes, a decoded circuit, an encodable starting ledger, the pinned
modulus and preservation of coordinates on successful point conversion.
The last assumption applies to source-to-witness construction. Equality of
the projected ledger does not imply equality of unrelated host state or
of error messages.

The [history equivalence](../../proofs/ConfidentialTokenBurnHistorySoundness.lean)
fixes the entire ordered list of public and private tapes and the final
machine. The witness count must equal the tape count before pairing them.
Each successful source call supplies the next ledger and read prefix.
No intermediate ledger is given to the theorem. The empty list preserves
the entering machine. The same checks and coordinate assumption apply
throughout. A failed history need not give the same error at the same step.

The [preflight proof](../../proofs/ConfidentialTokenBurnPreflight.lean)
checks input widths, available funds, the registered account and all four
entering coordinates before hash or curve evaluation. A failed check rules
out source success under the same modulus and coordinate assumptions.
A false opening still passes the screen and fails source evaluation.
The equivalence preserves the optional successor, excluding error messages.
Unsupported snapshots fall back to the source interpreter.

For a serial host retaining the prior state on each error, the accepted
subsequence alone reproduces the final ledger, read count and supply change.
The synthetic history submits an overdraft, a false opening, a debit of 2,
a stale retry, a fresh debit of 10 and another retry. Only 2 and 10 succeed.
Supply falls from 17 to 5. This models host rollback, with no claim about
native transaction finality or production performance.

The synthetic replay runs the source and decoded plan for debits of 0, 2
and 12. It compares all twelve slots and rejects six malformed inputs,
two overdrafts, a different caller and a false opening. Runtime operand preparation, storage
authentication and general Rust execution remain outside the theorem.

The [native comparison](../../scripts/proofs/DirectBurnNative.lean) replays
four calls across three histories. Starting with 12 spendable and 5 pending,
debits of 0 and 12 leave supply at 17 and 5. Two successive debits of 2
take supply from 17 to 15 to 13. The second call consumes the first source
successor and the first plan result, including all ten prior reads.

Rust recomputes the finite hash and curve tables from each synthetic
request using the Midnight primitives. Lean runs the source entrypoint,
prepares a witness and executes the decoded plan. The comparison checks
the caller, spendable ciphertext, pending ciphertext and supply against
Rust. The source and plan agree on all twelve projected slots and the
ordered reads. Unrelated trees and metadata use synthetic defaults.
These tables do not capture arbitrary VM executions.

The two linked calls also replay with one combined oracle table. Missing
hashes, conflicting answers and missing negation fail the checks. After
each positive debit, the source rejects the stale arguments and the plan
rejects the original witness. Rust separately checks re-preparation.

For each call, Lean checks the ten named operands, 34 operation groups,
34 skip entries, 15 public inputs and 98 synthetic private inputs. The
last ten circuit groups match the end of the public transcript. The
comparator rejects 40 single-operand changes and 452 single-field changes
to the tapes across the four calls.

The native test rejects a debit of 13. Six artifact mutations check the
debit, width, coordinate order, map slot, insert order and supply expression.
The replay changes each of the 24 earlier operations and eight guards in turn.

The [direct burn history proof](../../proofs/ConfidentialTokenBurnHistory.lean)
runs the same checked plan on successive modeled ledgers. Each witness
must satisfy the checked circuit. The old supply comes from the actual
machine and must match the witness before the write. For every successful
sequence, initial supply equals final supply plus the sum of all debits.
A positive burn rules out immediately repeating the same witness. The
argument gives no replay guarantee for zero burns or for other operations
which restore supply.

The Rust replay tries the original inputs again after burning two. Native
preparation succeeds but the circuit rejects the stale balance. A second
burn of two using the updated ciphertext and fresh seed succeeds, leaving
eight spendable, five pending and supply thirteen. After a full burn of
twelve, trying another twelve fails earlier during supply subtraction.
These tests exercise fresh preparation with old inputs. The theorem
reuses an entire witness, including the old supply.

The [delegated burn proof](../../proofs/ConfidentialTokenBurnFromSupply.lean)
covers `burnFrom` with the production field modulus, a canonical UInt128
supply cell and a canonical UInt128 amount input. The first 33 effects
preserve the cells and amount, including both guarded initializers for
the spend epoch. A successful call subtracts exactly the amount from
supply and preserves all other cells. Underflow rules out success.

The [spender proof](../../proofs/ConfidentialTokenBurnFromOperation.lean)
starts with a successful call. The account secret hashes to the returned
spender ID. The encryption secret derives the public key stored under
that ID in the entering ledger. The [identity check](../../proofs/ConfidentialTokenBurnFromIdentity.lean)
compares both parts of the 32-byte ID. The [key check](../../proofs/ConfidentialTokenBurnFromKey.lean)
compares both coordinates. A mismatched account hash or registered key
rules out success. These claims assume the source evaluator's supplied
oracles. They establish neither wallet provenance nor unique ownership
of a secret.

The [spend limit](../../proofs/ConfidentialTokenBurnFromLimit.lean)
starts with the circuit's UInt248 escrow witness. A successful call
requires the witness to fit UInt128 and cover the requested burn.
The checked subtraction reduces the witness amount by exactly the
decrease in public supply.

Under the same Jubjub group model as direct burn, the
[spender debit theorem](../../proofs/ConfidentialTokenBurnFromDebit.lean)
derives the decryption of the two input points and of the two points
reported by all four returned coordinates. With the same encryption scalar,
the first pair decrypts to the generator multiple of the witness amount
and the second to the generator multiple of the remainder.

The [ledger theorem](../../proofs/ConfidentialTokenBurnFromLedger.lean)
connects both pairs to the same owner and spender in the nested escrow
map. The proof derives the owner address from the circuit trace. The
[read proof](../../proofs/ConfidentialTokenBurnFromRead.lean) rules out
earlier bindings hiding any of the eight stored ciphertext coordinates. The
[write proof](../../proofs/ConfidentialTokenBurnFromWrite.lean) selects
the same two keys after the guarded epoch updates. The final supply
effects preserve the updated tree. The spender’s stored balance therefore
falls by the public supply decrease. Missing or mismatched spender records
rule out success.

The record holds four spender coordinates, four owner coordinates and
three memo fields. The [owner key check](../../proofs/ConfidentialTokenBurnFromOwnerKey.lean)
binds both public key coordinates to the owner's registration. For any
secret matching this key, the [owner debit](../../proofs/ConfidentialTokenBurnFromOwnerDebit.lean)
subtracts the same encoded amount. The two decryptions agree after the
burn if and only if they agreed before. A burn therefore preserves an
existing agreement and also preserves an existing discrepancy.

An isolated burn gives no guarantee of initial agreement. The
[approval proof](../../proofs/ConfidentialTokenApproveOperation.lean)
derives the owner secret from successful approval and binds both written
ciphertexts to the requested allowance under the registered keys. This
covers new and replacement approvals. The spender copy decrypts to the
allowance for every secret matching the spender key.

[Approval preserves both registrations and supply](../../proofs/ConfidentialTokenApproveFrame.lean).
For an [immediate delegated burn](../../proofs/ConfidentialTokenApproveBurn.lean)
by the same spender for the same owner, the successful burn supplies a
matching spender secret. Both stored copies then decrypt to the approved
amount less the burn. Public supply falls by the same amount. The result
requires two successful calls in one evaluation context, the transfer
Jubjub model, the production field modulus and an initial UInt128 supply.

The [history proof](../../proofs/ConfidentialTokenApproveHistory.lean)
extends this result to any number of consecutive successful `burnFrom`
calls for the same owner and spender under those assumptions.
`approve_burn_history` derives the starting allowance from approval and
the debits from the actual call inputs. Their sum fits both the allowance
and supply. The owner's registered secret opens the final owner copy to
the remainder. Every matching spender scalar below the group order opens
the other copy to the same amount. Supply falls by the sum of the debits.

`invalid_next_burn` rules out a successful next call with an excessive
request or an incorrect plaintext witness, even if supply covers the
request. The proof makes no liveness claim. It excludes unrelated calls,
replacement approvals within the sequence and changes of context.

### Approval refunds and replacement

The [refund proof](../../proofs/ConfidentialTokenApproveConservation.lean)
accounts for the owner's spendable balance and the allowance for one
spender. The [prior record check](../../proofs/ConfidentialTokenApprovePrevious.lean)
selects the four owner coordinates from the entering ledger. If either
map entry is absent, the contract requires two copies of the point
`(0, 1)`. This proof assumes the curve model interprets this point as
the group identity.

The [circuit checks](../../proofs/ConfidentialTokenApproveDecrypt.lean)
bind the sum of both entering ciphertexts to one UInt248 plaintext.
The new allowance must fit within this total. The new spendable balance
and owner escrow copy decrypt to the same combined value as before.
When the entering spendable amount fits UInt248 and the old allowance
fits UInt128, their known plaintexts determine the exact numeric sum.
The proof does not recover separate plaintexts from arbitrary ciphertexts.

The [three-call proof](../../proofs/ConfidentialTokenApproveReplacement.lean)
covers consecutive approval, delegated burn and replacement for the same
pair under the assumptions above. The [burn preserves the registered keys
and spendable balances](../../proofs/ConfidentialTokenBurnFromFrame.lean).
If the first approval reserves 5 from 12 and the spender burns 2, the
replacement has 7 spendable plus 3 refundable. The proof derives this
rule for every successful sequence. A positive burn rules out any
successful replacement using the original plaintext total.

`replace_after_burns` covers zero or more consecutive delegated burns
between the approvals. The refund equals the allowance minus all debits.
The replacement limit equals the original available amount minus those
debits. `incorrect_refund_rejected` rules out any different claimed total,
even for a replacement below the limit. Unrelated intervening calls fall
outside this proof.

The [conservation proof](../../proofs/ConfidentialTokenEscrowConservation.lean)
allows repeated replacements interleaved with delegated burns for the same
pair. At every step the original available total equals the owner's liquid
balance plus the current allowance plus all delegated burns. The proof
recovers the original total from the first approval and reads the liquid
ciphertext from the ledger. Other accounts need not have zero balances.
The public supply decrease equals the cumulative burns.

`mixed_replacement_rejected` rules out both an excessive request and an
incorrect available-total witness after any such history. This result uses
the curve and memo assumptions below, the identity point encoding and a
bounded initial supply. It covers successful source calls in one context.

The curve, memo and context premises can hold together with a successful call. The
[example](../../proofs/ConfidentialTokenEscrowExample.lean) uses addition modulo the
Jubjub scalar order as the group and an arithmetic hash. There an owner with 12 approves
5, the spender burns 2, and `conserved` applies the theorem to that history. The example
says nothing about the native curve or SHA-256.

The [intervening call proof](../../proofs/ConfidentialTokenEscrowFrame.lean)
lets the mixed history include `clearMemos`, `totalSupply`, `isRegistered`,
`balanceOf`, `pendingOf`, `computeAccountId` and `allowance` at any point
after the first approval. Lean checks the names and effects of these seven
source entrypoints. Each successful call preserves the public cells,
registered keys, liquid balances, escrow records and spend epochs for all
accounts. Clearing credit memos leaves the separate escrow memo intact.
Transaction-local queues lie outside this guarantee. Transfers, new mints
and burns for other pairs still fall outside the history.

### Reading owner memos

The [owner memo proof](../../proofs/ConfidentialTokenApproveMemoOpen.lean)
reads the last three fields of the escrow record for the selected owner
and spender. After any successful approval, including replacement, the
owner reads the requested allowance. After an immediate successful
delegated burn for the same pair, the same registered secret reads the
allowance minus the burn. For an approval of 5 followed by a burn of 2,
the two memos open to 5 and 3.

The [mixed history proof](../../proofs/ConfidentialTokenEscrowHistory.lean)
chooses one registered owner secret before considering later calls.
`escrow_history_memos` shows this secret reads every reachable memo across
successful replacements and delegated burns for the same pair. Both
escrow copies agree under the registered keys. Replacement resets the
allowance. Supply continues to reflect all previous burns.

`changed_amount_excludes_old_memo` proves a memo opening to a different
amount cannot occupy the current ledger path. A reader still needs the
current ledger state. Two writes of equal amounts are indistinguishable
by amount alone.

The [decoder](../../proofs/ConfidentialTokenEscrowMemoOpen.lean) multiplies
the ephemeral point by the owner secret. The [source trace](../../proofs/ConfidentialTokenEscrowMemo.lean)
binds the shared point to the same randomizer used for the ephemeral
point. The decoder hashes the little-endian coordinates, hashes the
digest with the padded escrow domain and subtracts the low 31 bytes
as a field element. The proof assumes multiplication succeeds for valid
points and bounded scalars, valid points have unique coordinates, and
both sides use the same hash oracle. It establishes recovery under these
assumptions. Fresh randomness, confidentiality and compiler preservation
need separate evidence.

### Native histories

The first native history starts with 12 spendable and 7 pending. A transfer
of 5 leaves 7 spendable, 12 pending and supply 19. An attempt to spend 13
from the original snapshot fails. The second history starts with 12 minted,
transfers 5 and burns 2. Supply falls to 10, with 5 spendable and 5 pending.
The third history starts with 12 spendable, 5 pending and supply 17. Burns
of 0, 2 and 12 from separate copies of the same state preserve the pending
ciphertext. The decrypted balance and the public getter each fall by the
burn amount. Witness collection rejects 13. Changing the private balance
from 12 to 13 on a burn of 2 fails the native check.

The [fourth history](../../scripts/proofs/native/approve.rs) starts with 12
spendable, approves 5, replaces the allowance with 10 and clears the
allowance. The owner has 7, 2 and 12 spendable after each step. Both
escrow copies and the owner memo match each new allowance. Supply stays
at 12 and the spender's balance stays unchanged. Witness collection rejects
a replacement of 13. Native checks reject changes to either registered key
and a different ciphertext for the same previous owner amount.

The same history branches from the first approval and burns 2. The
previously accepted replacement witness for 10 now fails the native
check. A fresh witness reserves 10 and leaves zero spendable. Witness
collection rejects 11. Clearing the allowance returns 10 to the owner.
The spend epoch stays at 1 through replacement and clearing.

On another branch, a replacement for 9 succeeds after the first burn.
Starting again from the first burn, the owner clears one credit memo at
credit epoch 1. Epoch 0 fails. All escrow fields stay unchanged.
The same replacement witness still succeeds on a copy of the cleared
state. From the cleared state without replacement, the spender burns 1
more. The owner now has 7 liquid and 2 refundable. The prior witness for
9 fails against this state. A fresh witness for 9 succeeds, leaving zero liquid and spend
epoch 2. Witness collection rejects 10.

Continuing from the replacement for 9, the spender burns 4 at epoch 3.
The owner then replaces the allowance with 1. Supply ends at 5, with 4
liquid. One key reads the six stored memos as 5, 3, 2, 9, 5 and 1.
The test also compares the three fields of the memo for 3 with those
of the final memo. The old record still opens to 3.

For the final replacement, 4 liquid plus 1 reserved plus 7 burned equals
the initial 12. Witness collection rejects a request for 6. The native
check rejects a request for 1 when only the available-total witness
changes from 5 to the previous 9.

The fifth history approves 5 out of 12 for a spender. Delegated burns
of 0, 2 and 5 start from separate copies of the approved state. Both
escrow ciphertexts and the owner memo decrypt to the remainder. Supply
falls by the amount, the spend epoch advances to 1 and both accounts keep
their liquid and pending balances. Witness collection rejects a spend of 6.
The [native checks](../../scripts/proofs/native/burn_from.rs) reject separate
changes to the account secret, encryption secret and each registered key.
Replacing any one of the four stored points with the corresponding point
from the other ciphertext also fails with the original witness. The checks
reject returning the owner as caller and skipping a spend epoch.

Continuing from the burn of 2, a second burn of 3 advances the epoch to 2.
Both escrow copies and the memo decrypt to zero. Supply falls from 10 to 7.
The same intermediate state rejects a request for 4. Changing only the
second burn's plaintext witness from 3 to the original 5 fails the native
circuit check.

These histories use synthetic keys and the native circuit checker. They
generate no zero-knowledge proofs and submit no transactions. Two other kinds
of evidence cover the same operations.

- **Proofs and finalized calls.** The
  [localnet scenario](#native-host-and-staged-installation) proves and submits
  calls to `transfer`, `approve`, `burn` and `burnFrom`. A finalized run on
  Ledger 10 needs evidence.
- **Correspondence between source and circuit.** Lean theorems compare source
  calls with the decoded circuit and ledger plan.

[Token call equivalence](#token-call-equivalence) covers all of these operations and
states what stays open. [Entrypoint status](#entrypoint-status) lists each theorem.
Agreement between the circuit model and the native Rust implementation is tested on
finite cases, not proved.

## Composed mint

`TokenMinter.claimMint` binds the ordered `Bytes32` recipient and `UInt 128`
amount to the actual `ConfidentialToken.mint` call. The caller discloses the
commitment. The callee discloses the recipient for its ledger map operations
and writes the disclosed updated total supply. The proof records the exact
argument order and the checked supply update.

The default-layout mint check observes supply moving from 0 to 10, then to
17 or 18 on separate branches. It decrypts the pending funds and newest memo,
checks the previous memo, reaches the UInt128 limit and rejects overflow.
A stale epoch, a different key and a new ciphertext for the same prior amount
all fail with otherwise valid inputs.

The composition test uses fresh caller and callee artifacts. It checks the
mint supply, ciphertext, memo and epoch, then checks one caller counter
advance. Changing either committed argument leaves the caller independently
checkable and prevents the pair from assembling into one intent.
[Caller source](../../examples/openzeppelin/ConfidentialTokenComposition.lean) · [Mint proof](mint-proof.md) · [Native check](../../runtime/tests/confidential_token.rs)

```sh
mkdir -p build/experiments .lake/build/lib/lean/examples/openzeppelin
artifacts=$(mktemp -d "$PWD/build/experiments/committed-mint.XXXXXX")
trap 'rm -r "$artifacts"' EXIT
target=profiles/midnight-ledger-10-zkir-4.0.0-rc.2-target.json
lake build noctium
lake env lean -o .lake/build/lib/lean/examples/openzeppelin/ConfidentialToken.olean \
  examples/openzeppelin/ConfidentialToken.lean
.lake/build/bin/noctium compile examples/openzeppelin/ConfidentialToken.lean \
  --target "$target" --emit ledger --emit witness --output "$artifacts/callee"
.lake/build/bin/noctium compile examples/openzeppelin/ConfidentialTokenComposition.lean \
  --target "$target" --emit ledger --emit witness --output "$artifacts/caller"
NOCTIUM_MINT_ARTIFACTS="$artifacts/callee" \
  python3 -B scripts/proofs/run-native-assurance.py confidential_token \
  confidential_token_mint_native_observation -- --ignored --exact
NOCTIUM_MINT_BINDING_ARTIFACTS="$artifacts" \
  cargo +1.100.0 test --manifest-path runtime/Cargo.toml --locked --offline \
  --test confidential_token \
  confidential_token_mint_binds_recipient_and_amount_across_calls -- --ignored --exact
```

### Saved circuits for the Rust tests

The Rust tests embed the relations, Impact plans and witness controls in
[`confidential-token/321`](../../runtime/tests/fixtures/confidential-token/321).
Build `noctium`, then compare them with fresh compiler output:

```sh
python3 -B scripts/check-confidential-token-fixtures.py
```

After a reviewed source or compiler change, run it with `--write` and rerun
the token tests.

### Offline proofs for one linked intent

Export `NOCTIUM_CLAIM_MINT_PROOF_SRS` and `NOCTIUM_MINT_PROOF_SRS` with the
local paths to `bls_midnight_2p9` and `bls_midnight_2p15` respectively. The test checks
the parameter and artifact digests before loading them.

```sh
bash scripts/proofs/replay-mint-caller-native.sh --linked
```

The replay builds the caller and callee once. Lean checks the emitted
mint relation and Impact plan and rejects substitutions from the caller.
The ledger library attaches two V4 proofs. The test verifies both against
the ledger's public inputs and checks the link between the two calls.
Each verifier rejects the other slot's proof and a different intent commitment.
The test compares both serialized verifier keys with SHA-256 pins from a
separate upstream zkir compile at revision 7a51b3385bbf4bce3604df87a7c70867c9ab43c0.
The test uses fresh local keys, synthetic contexts and an unfunded intent.
After both proofs verify, the test records each call's operations, counters,
effects, parent commitment and processor inputs in a private temporary file.
The [Lean replay](../../scripts/proofs/ConfidentialTokenMintLinkedAgreement.lean)
recomputes each preview and binding. The Rust hash primitive takes the
caller's opening alone for its header and the mint opening plus three
arguments for the callee. Changing the parent bytes changes only the
first field. Changing the opening changes only the second.

The [caller processor](../../proofs/ConfidentialTokenClaimProcessor.lean)
checks 208 instructions, 43 public fields and 15 skip positions. Lean packs
the recipient bytes and checks the mint opening, recipient and amount
against the hash operands. Given the observed hash result, a successful
run satisfies the decoded scalar circuit and its activity schedule.
The typed mint processor checks 317 instructions, 300 fields and 75 skips.

In this single-owner fixture, Lean compares the caller's final hash
operands with the mint opening and three arguments. The
[binding proof](../../proofs/ConfidentialTokenClaimBinding.lean) shows
why this comparison detects a different opening, recipient or amount.
The funded test below never sends private operands between owners.

Both tests check the [public claim](../../proofs/ConfidentialTokenClaimObservation.lean).
Lean decodes the route read and the claim from the caller's Impact groups.
The route must match the second call's address, the selector must name
`mint` and the commitment must match the second call's public commitment.
The offline test uses the attached call. The funded owner uses the frozen
draft. Changing the target, selector or commitment fails the check.
The address comparison alone does not authenticate a deployment or verifier key.

The replay removes the temporary files on exit. The native serializers,
JSON exchange and cryptographic sidecar remain trusted. See the
[accepted mint theorem](mint-proof.md#one-accepted-processor-run) for the
assumptions linking the caller count and recipient credit.

### Funded cross-contract mint on localnet

The native Rust test deploys both contracts, registers a synthetic recipient key
and proves the caller and mint together in one DUST-funded transaction. The
finalized receipt includes both contracts' states. It confirms one caller
issuance, a supply increase from zero to 12, credit epoch one, and the expected
pending ciphertext and memo. The test compares both complete tagged post-states
with native execution from the preceding finalized state.

The development replay checks the funding segment against the finalized
transaction ID and extrinsic hash. Add `--include-dust` to print the
public spend count and total in specks with the receipt report digest.
The fixture selects one to eight positive contributions. The funding
margin means the amount spent might exceed the minimum required fee.
This observation does not identify the payer. Earlier receipts have no
retained spend breakdown.

#### Retained mint replays from 18 December 2026

The [public records](mint-replays-2026-12-18.json) cover two separate
runs on clean revision `1c5f6cc0e2db3860641800f6cb70df0f5c334c57`.
The funded run finalized token deployment, caller deployment, registration
and mint at heights 7, 10, 14 and 19. The mint spent 176731749680422
specks in one DUST contribution. The other run checked the proof, four
processor histories and five freshly emitted files.

Run the offline comparison from a checkout with the recorded Git history.

```sh
python3 -B scripts/proofs/check-funded-mint-evidence-join.py
```

The checker reconstructs both outputs, checks their SHA-256 digests and
verifies 73 source and tool files plus the historical case against Git.
It compares operation identities, receipt fields, DUST linkage and mint
artifact digests. Add `--artifacts DIR` to check all five emitted files
byte for byte. The offline check relies on the live producer for canonical
chain membership and extraction from the sealed transaction. It grants no
release approval. The combined replay stays pending.

On 16 December 2026, the [funded replay](../../scripts/proofs/replay-confidential-token-funded-public.py)
at `82cfcfb409a9ead2b73ae643ab26ebd822284804` verified four finalized receipts
on Ledger 9.
The inclusion and finalization heights were 6 for token deployment, 9 for
caller deployment, 13 for registration and 18 for the two-call mint.
The public report SHA-256 was
`6fcb73a013f22f6bbdb180ec6b62469f612de44cc67d59eb2c4d0434e7cb0f47`.
The submitted slots shared intent ID
`62f2255d61b3faa1b85a3b1956764623f1471c73bb3d4cf5505d79752ba559b1`.

| Slot | Operation | Installed verifier SHA-256 |
| --- | --- | --- |
| 0 | `claimMint` | `e67f174ac9602d3f74104255ec2870be5c8ee81cc77977169736866f3b72e5d1` |
| 1 | `mint` | `0e22dd3e1b8a3168dfa9ce294ef5ce342c97d21877f6773df28a9549b9fc1633` |

Before releasing their proofs, [both owners](../../scripts/proofs/native/funded_fields.rs)
replayed their own instructions and skip positions. Lean reconstructed each
binding and commitment and compared all 43 caller fields and 300 mint fields
with the frozen draft. The coordinator compared both attached calls with the same
draft before submission. The [receipt check](../../scripts/proofs/native/receipts.rs)
bound the submitted transaction to both finalized states, compared the sealed
parent binding and all 343 fields with the draft, then verified both V3 proofs
against the installed keys. Substituting the registration binding changed
only the first field of each statement. Both proofs then failed verification.
The receipt alone does not expose
the private inputs or reconstruct either vector. Each owner removed its
temporary case before returning its proof.

The 2026-11-22 run used Ledger 9.1.0.1 and ZKIR 3.2.1 on the development genesis
`823383ec0302be8417cfcbcc62f21df08f4047bca37aaea89e3f54b550ebae1d`.
Finalized block `86e48eaaddf1cdfede2c10808d56e5874dc3b82b3a5cbeaf910561ae14633a66`
includes the composed mint. The caller was
`5cc249283f623f3f4966ccfaa93c406f5c26c8cd7abd5a50d9234bcf2e3ef42e`
and the token was
`7fa59ac1f5dd9bfa9e8bcf5f87dcdb6c0d5132da034e4afc732daa9845ea3be9`.

The separate-owner replay runs a caller child and a callee child on the same
development host. The callee prepares the private registration and mint
witnesses. Each child keeps its call preimage and proves its slot against the
same frozen draft. The coordinator receives public offers, expected public
post-states and detached proofs. The test supplies both children an agreed
synthetic opening outside the public exchange. Swapping the proof slots fails
before submission.

Block 61787
(`c1b69eb69ff24419c05c3b2653bf5e97d5c53a304016a5cd3fc9944688f31ae1`)
finalized this replay at extrinsic index 4, with Blake2b-256
`38daa915e845fc792432196836efb3737c765d518f97271e8664234948192840`.
Both finalized states match the proof owners' checked transitions. Independent certification of both deployed operations remains in [issue 105](https://github.com/awjreynolds/noctium/issues/105).

The current [funded observer](../../scripts/proofs/native/receipts.rs)
reads the two submitted calls in order from the sealed transaction.
For each address and entrypoint, the verifier bytes installed at deployment
must match the authenticated bundle and the final contract state. The
public report records each slot with its address, entrypoint, bundle
profile digest, installed verifier digest, deployment state digest and
linked intent ID. The checker compares these records with the pinned
verifiers and four receipts. This local check relies on the host's
finalized state observations. The older report above predates these records.

Local assurance changes use python3 -B scripts/proofs/run-native-assurance.py --localnet confidential_token with the chosen case and test arguments. This patches a temporary copy of the original driver after checking its pinned digest. Supply the bundle, SRS and loopback endpoint variables below. The fresh isolated node uses http://127.0.0.1:29944.


For a fresh run, use the compiler commands above, generate each entrypoint's
keys with the pinned native ZKIR tool, and assemble `caller-bundle`,
`register-bundle` and `mint-bundle`. Set `NOCTIUM_CONFIDENTIAL_MINT_BUNDLES` to
their parent directory and `NOCTIUM_CONFIDENTIAL_MINT_SRS` to the parameter
cache. For `CALLER`, `REGISTER` and `MINT`, set
`NOCTIUM_CONFIDENTIAL_MINT_<ROLE>_SHA256` to the manifest digest and
`NOCTIUM_CONFIDENTIAL_MINT_<ROLE>_SRS_SHA256` to the SRS digest. The three
circuits use K9, K13 and K15 in that order. The development fee proof uses
the K12 SRS and DUST keys. [Native key generation](native-toolchain.md) ·
[Bundle assembly](portable-artifacts.md#build-and-use)

```sh
NOCTIUM_CONFIDENTIAL_MINT_NODE=http://127.0.0.1:29944 \
  python3 -B scripts/proofs/run-native-assurance.py --localnet confidential_token \
  confidential_token_funded_mint_finalizes_registered_key_and_checked_pair \
  -- --ignored --exact --nocapture
```

The delegated-spend nonce preimage fits existing source operations:
`persistentHashVector32([seed, domain, owner, spender, toBytes32(epochNative)])`.
The pinned mixed record hashes four Bytes32 values followed by one canonical
Field, also 32 little-endian bytes. Alignment contributes no hash tags, so both
encodings produce the same 160-byte preimage. The delegated circuits now use this exact preimage. Readable witness
expressions share the existing typed `toBytes32` serialization route. [Native nested-map leaf deletion](native-map-remove.md) now supplies the
ledger primitive used for exact refund/replacement behavior.

The lifecycle then approves two for Bob and replaces the approval with three.
Replacement first refunds the prior two, so Alice ends with one spendable, one
pending and three escrowed. Bob keeps five pending and supply stays ten.
Independent group arithmetic checks both encrypted escrow copies and the owner
memo. Pending balances, credit counters and memo Lists stay unchanged. A valid
rerandomized old owner ciphertext rejects when used as the refund candidate.

Bob then transfers two from Alice's escrow into his pending pool and burns the
remaining one. Both escrow ciphertexts decrypt from three to one to zero, and
the owner memo carries each new remaining amount. Spend epochs advance from
one to two. Bob's pending balance reaches seven and his credit epoch reaches
two. Alice keeps one spendable and one pending, public supply ends at nine.
The delegated transfer consumes distinct spend/credit seed replies. Overspending
rejects with checked unsigned subtraction before native execution.

The [source constructor](constructors.md) takes public name, symbol and UInt8
decimals. It initializes sealed metadata and sets the initialization flag.
Maps and counters start empty and supply starts at zero. The lifecycle uses
`construct_state`, then checks Noctium Token/NOC/6 metadata again at the end.
Opaque strings use native Compress alignment with their exact UTF-8 bytes.

### Source proof for `totalSupply`

`proofs/ConfidentialTokenTotalSupply.lean` binds its subject to
`ConfidentialToken.entrypoints[7]` in the imported example. The registered
functional proof covers a fixed source context with the production field
modulus, no inputs, initialized state, a canonical UInt128 supply cell and no
pending unshielded settlement data. Other ledger fields remain arbitrary. Under
those assumptions the actual source entrypoint returns exactly
`("supply", UInt128 supply)` and preserves the full ledger state. The
nonvacuity witness assumes the constructor's explicit `initialized = true`
write and the default `totalSupply = 0`. Constructor execution has its own
native evidence.

The getter circuit declares no public inputs. The privacy obligation compares
successful source outcomes for the same context and ledger state. Focused
controls reject a missing supply cell, a changed returned value, a privacy
proof submitted for the functional role, and a proof submitted for a different
source entrypoint. This is source interpreter evidence. It does not qualify
native bytes, deployed keys, mint or burn invariants, or a release policy for
other entrypoints.

The transfer and burn replay below checks both getter proofs.

### Native `totalSupply` read and return proof

The native proof checks the field-aligned Ledger 9.1.0.1 and ZKIR 3.2.1
getter. An accepted read of slot 6 preserves the modeled native state vector
and records the exact field in the read trace. The range instruction bounds
any satisfying assignment to UInt128, and the output returns the same field.
The [native acceptance theorem](../../proofs/ConfidentialTokenTotalSupplyNative.lean)
starts with a typed field in slot 6. It allows arbitrary proposed input
streams, public groups, returns and final machine state. A witness exists
exactly when the field fits UInt128, the public stream contains only this
field, the private stream is empty, and the groups, output and machine
state match the checked read. This theorem needs no source execution.

The [history theorem](../../proofs/ConfidentialTokenEscrowSupplyNative.lean)
links the getter to the supply at the start of a mixed history. The source
proof derives each burn's amount bound from the successful circuit. It
uses the production field modulus and an initial UInt128 supply. No curve
or memo assumptions enter the supply calculation.

If slot 6 encodes the final source cell, the only accepted public input
and return are the initial supply minus all delegated burns. Once any
positive amount has burned, even a later replacement cannot restore the
initial public stream. The native history test reads the fresh getter at
each checked snapshot and compares the complete state before and after.
The encoding link is an assumption. The proof does not establish native
execution of the preceding state changes or authenticate a deployed ledger.

### Delegated burn supply write

The [supply write proof](../../proofs/ConfidentialTokenBurnFromNativeSupply.lean)
checks the last six Impact operations of `burnFrom` and decodes 13 selected
ZKIR instructions from the fresh build. The ZKIR projection includes the
private debit, public supply, both input bounds, negation, addition, result
bound and six ordered Impact groups. The caller return lies outside the
projection. The replay rejects a changed negation operand, a widened result
bound and a write redirected from slot 6 to slot 7.

`exact_debit` proves a wrapped negative subtraction cannot fit UInt128.
`preserves` derives the final slot encoding from the entering encoding,
successful source call, matching debit, satisfying projected assignment and
successful execution of the six modeled operations. The scalar vector changes
only at slot 6. The read trace gains the prior supply. `source_complete`
constructs a witness for the projection from the source call and shows the
next modeled getter reads the reduced amount.

The [Impact evaluation proof](../../proofs/ConfidentialTokenBurnFromImpactSupply.lean)
decodes the final six operations and evaluates their expressions. Given
the entering supply and the same debit in the Impact environment, the
decoded program produces the six groups of the projected ZKIR witness
and writes the reduced value. The replay rejects substituting the old
supply for the subtraction or disabling storage on the value push.

The [escrow proof](../../proofs/ConfidentialTokenBurnFromNativeEscrow.lean)
extends the check to the preceding four Impact operations and four ZKIR
rows. The write follows slot 7 and the owner key, pushes the spender key
and an eleven-field escrow record, then rebuilds both maps and the ledger
vector. The supply read still sees the original value in slot 6. The debit
leaves the new escrow in place. The replay rejects changes to the spender,
record order, storage flag, insertion depth and result wire order.

The [group proof](../../proofs/ConfidentialTokenBurnFromEscrowGroups.lean)
links all ten ordered groups to this execution. It assumes a strong ledger
vector with the owner map path present and the original supply in slot 6.
Both halves of each key must agree with the input wires. The evaluated
record must agree with wires 266 through 276.

The [result proof](../../proofs/ConfidentialTokenBurnFromEscrowResults.lean)
checks nine more ZKIR rows. For a witness satisfying these rows and the
supply projection, the same debit fits both the private balance and the
public supply. The first ten fields are the coordinates of five valid
points in order. The last field adds the mask limb to the private remainder
using field arithmetic. The replay rejects a changed debit operand, a wider
remainder, a substituted point and the wrong mask limb.

### Delegated spend counter

The [counter proof](../../proofs/ConfidentialTokenBurnFromSpendEpoch.lean)
checks the slot 8 increment, the read after insertion and the circuit
equality between the requested and observed UInt64 values. With an existing
counter, the last sixteen operations produce a successor exactly when the
requested value equals the old value plus one. A stale claim, a skipped
value or an increment past the UInt64 maximum yields no successor.

The [initialization proof](../../proofs/ConfidentialTokenBurnFromEpochInit.lean)
starts nine operations earlier. Given the owner's counter map, the machine
checks whether the spender has an entry. An incorrect presence bit fails
the membership read. A missing entry starts at zero, so the first accepted
claim is one. An existing entry keeps its value until the increment.

The [combined proof](../../proofs/ConfidentialTokenBurnFromEpochGroups.lean)
uses one assignment across the counter setup, increment and supply
projections. It checks the last 25 scheduled Impact operations. When the
entry exists, four creation operations stay inactive. Their public groups
contain 8, 6, 5 and 1 zero fields. On success, the modeled vector contains
the new counter, escrow record and supply. The replay rejects eight changes
to the increment and equality checks, four to the initialization plan and
four to the guarded circuit rows.

The [owner setup proof](../../proofs/ConfidentialTokenBurnFromEpochOwner.lean)
starts with the outer counter map in slot 8. A missing owner receives an
empty map before the spender check. An existing owner keeps every entry.
The model covers the emitted `New` operation with field tag 2. The VM
consumes the weak tag and pushes a strong empty map. The replay rejects a
different slot, a different tag, a substituted operation, an extra operand
and an unconditional insertion.

The [owner group proof](../../proofs/ConfidentialTokenBurnFromOwnerGroups.lean)
extends the execution to the final 35 of 93 scheduled Impact operations.
When the owner exists, the five creation groups contain 4, 6, 5, 1 and 1
zero fields. Separate theorems check the skip widths for both owner and
spender creation. Four altered circuit rows test the comparison, owner key
and guards for map creation and insertion.

### Delegated escrow read

The [source proof](../../proofs/ConfidentialTokenBurnFromRead.lean)
recovers all eleven fields from the entering escrow record on a successful
call. The [ledger read](../../proofs/ConfidentialTokenBurnFromEscrowRead.lean)
checks the owner and spender in slot 7, then compares the record at those
keys with the expected fields. A missing key, a node of the wrong kind or
a mismatch in any field prevents success. The read leaves the vector
unchanged and adds two membership observations and one record to the trace.

The [read and update proof](../../proofs/ConfidentialTokenBurnFromReadGroups.lean)
connects the final 48 of 93 scheduled Impact operations. Given a successful
source call and a matching encoding at the selected keys, the read accepts
exactly two positive membership flags followed by the eleven source fields
in order. These include the three memo fields. The combined execution also
requires the next spend counter. The replay rejects seven changes covering
public input order, both membership checks, memo wires, the slot, the key
order and the order of the ciphertext fields.

Lean checks the emitted JSON during elaboration. The projections cover
107 of 669 ZKIR instructions, including the separate record producer checks.
The combined theorem assumes canonical source fields and a matching ledger
path, well-formed optional counter entries in slot 8, the original supply
and agreement between operands and selected wires.

### Delegated burn input order

The [stream proof](../../proofs/ConfidentialTokenBurnFromStreams.lean)
checks the positions, visibility and order of all 39 public and 98 private
input declarations. Nineteen declarations overlap the 107 rows above.
Together the checks inspect 225 distinct rows. Declaration checks alone
do not prove the computation using those inputs.

Given a witness bound to the two ordered streams, `bind_all` derives the
input slices for the escrow read, owner setup, spender setup, increment
and supply update. The row constraints and group values for each fragment
remain separate obligations. The following positions start at zero.

| Stream | Positions | Meaning |
| --- | --- | --- |
| Public | 0 through 13 | Two addresses split into two limbs each, then five pairs of point coordinates |
| Public | 14 and 37 | Requested and observed spend counters, equal on success |
| Public | 15 through 21 | Initialization, both memberships and four registered key coordinates |
| Public | 22 through 34 | Two membership flags and eleven escrow fields |
| Public | 35 and 36 | Owner and spender counter presence |
| Public | 38 | Original supply |
| Private | 0 | Debit |
| Private | 65 | Private balance input |

The replay rejects an extra declaration, reordered public keys, reordered
private bytes, changed balance visibility and a renamed counter. The
[equivalence theorem](#delegated-burn-equivalence) covers the complete
witness relation and the ledger encoder.

### Delegated burn ledger execution

The [full successor theorem](../../proofs/ConfidentialTokenBurnFromFullSuccessor.lean)
starts from checked Impact and ZKIR bytes. The [Impact decoder](../../proofs/ConfidentialTokenBurnFromImpactBytes.lean)
checks the target, entrypoint, 25 read declarations, 18 guards, 93 operations
and public caller reference. Ten altered files fail this check. The decoder
does not interpret the constructor, state metadata or embedded circuit.

Given a successful source call, encoded state, checked arguments, the production
field modulus and successful witness preparation, Lean derives all 11 escrow
outputs. The [seed proof](../../proofs/ConfidentialTokenBurnFromSourceSeed.lean)
links the seed, both addresses and counter to three domain-separated hashes.
The [curve proof](../../proofs/ConfidentialTokenBurnFromSourceCurve.lean) follows
the two ciphertext updates and the owner memo. The [return proof](../../proofs/ConfidentialTokenBurnFromSourceReturns.lean)
matches eight ciphertext coordinates, two ephemeral coordinates and the masked
amount. The proof uses the same hash and curve oracles on both sides.
The [operand proof](../../proofs/ConfidentialTokenBurnFromImpactOperands.lean)
constructs the environment from arguments, ledger reads and source outputs.
All [18 guards](../../proofs/ConfidentialTokenBurnFromImpactGuards.lean) pass.
One witness satisfies the 669 circuit rows and both input streams. Execution
produces the stated read trace and matches the source caller, supply, selected
escrow and counter. The [successor proof](../../proofs/ConfidentialTokenBurnFromSuccessor.lean)
preserves vector length and the other nine slots. For every other owner and
spender pair, [both lookups](../../proofs/ConfidentialTokenBurnFromEscrowFrame.lean)
return the same escrow and counter as before, including absent entries.
This covers first use when the operation creates an owner map or counter.
The [escrow encoding proof](../../proofs/ConfidentialTokenBurnFromEncodedEscrow.lean)
also re-encodes the entire successor escrow map and matches slot 7, including
entry order. The [counter proof](../../proofs/ConfidentialTokenBurnFromEncodedCounter.lean)
does the same for slot 8. Creating a missing owner map or counter before
the increment leaves the same order as writing the final value once.
The [source frame](../../proofs/ConfidentialTokenBurnFromSourceFrame.lean)
preserves four cell lookups and five tree lookups. Together these results
prove that encoding the successful source successor yields the complete
12-slot vector produced by the decoded plan. This claim covers the fields
represented by the encoder. Native oracle correspondence remains open.

The [fragment theorem](../../proofs/ConfidentialTokenBurnFromImpactRun.lean)
connects all 93 scheduled Impact operations for the pinned `burnFrom` build.
Guarded creation steps run only when their entries are missing. The proof
uses the typed path and record evaluator for the first 87 operations and
the scalar evaluator for the last six. All fragments share one witness.

| Operations, starting at zero | What the proof checks |
| --- | --- |
| 0 through 25 | [Argument checks](../../proofs/ConfidentialTokenBurnFromArguments.lean) append the owner, spender, ten point coordinates and requested counter to the read trace without changing the ledger. |
| 26 through 44 | [Registration reads](../../proofs/ConfidentialTokenBurnFromRegistration.lean) require initialization and both stored keys. [Source agreement](../../proofs/ConfidentialTokenBurnFromRegistrationGroups.lean) links the owner key to the supplied point and the spender key to the source result. |
| 45 through 92 | The escrow read, optional counter setup, increment and writes check the old record and next counter, then replace the escrow and reduce supply. |

The theorem assumes a successful source call, local ledger encodings,
matching operands and input streams, and satisfaction of selected circuit
constraints. Under these assumptions, execution succeeds exactly when
the key coordinates, old record and next counter agree. The result fixes
the modeled vector and its read trace. The full successor theorem above
uses this fragment result to establish agreement for all twelve slots.

The registration and argument checks reject fourteen altered artifacts.
They inspect 45 and 36 circuit rows respectively. Seven overlap the input
declarations, bringing the total to 299 distinct rows out of 669. This
count includes declarations. The [typed decoder](../../proofs/ConfidentialTokenBurnFromRelation.lean)
now checks all 669 instructions in the fresh ZKIR, including point negation,
point equality and field conversion to 32 little-endian bytes. This circuit
uses a 96 KiB parser limit. The default stays at 64 KiB.

The [projection proof](../../proofs/ConfidentialTokenBurnFromFullCircuit.lean)
derives eight ledger fragments and the escrow producers from one satisfying
assignment. The layout check fixes the order of the public and private inputs,
Impact groups, skips and returned spender limbs. It checks selected operands
by position. Type checking alone does not fix every operand in the circuit.

The [opening proof](../../proofs/ConfidentialTokenBurnFromNativeOpening.lean)
uses the same secret for the incoming and outgoing spender ciphertexts.
Under the Jubjub model, they decrypt to encodings of the old balance and
the old balance minus the debit. Public supply falls by that same amount.
Both subtractions stay in range. Five altered opening operands pass the
ledger layout check and fail the additional opening check.

The [record proof](../../proofs/ConfidentialTokenBurnFromNativeRecord.lean)
binds all eight stored ciphertext coordinates to the four input points.
The same secret used for the two openings generates the spender key
read by the registration fragment. The owner key coordinates match the
owner point. Five substitutions pass the earlier layout checks and fail
the record check.

The [owner update](../../proofs/ConfidentialTokenBurnFromNativeOwner.lean)
subtracts the same encoded debit for any secret matching the registered
owner key. If both old ciphertexts decrypt to the same value, both new
copies decrypt to the old balance less the public supply debit. Agreement
of the old copies is a precondition. The circuit checks the spender opening.
Six further substitutions preserve earlier checks and fail the owner check.

The [memo proof](../../proofs/ConfidentialTokenBurnFromNativeMemo.lean)
uses one scalar for the ephemeral point and the shared owner point.
It checks the hash of the shared coordinates, then the hash of the digest
and the padded `OZ_CFT_escrow_owner_v1` domain. Adding the low 31 bytes
of the mask to the remaining balance does not wrap in the field.
The [byte packing proof](../../proofs/ConfidentialTokenBurnFromNativeBytes.lean)
checks the order and width of three 32-byte private inputs and all 90
multiply-add rounds. Five memo and nine packing mutations fail.

The [derivation proof](../../proofs/ConfidentialTokenBurnFromNativeDerivation.lean)
binds the caller to the hash of the first block. The second block produces
the opening secret under the padded `ElGamal:secretToScalar` domain.
The third supplies the seed for three hashes, each with a distinct domain,
the same two addresses and the 32-byte little-endian spend epoch.
The scalar conversions use the low 31 digest bytes. Seven substitutions fail.
The proof treats the first two blocks as separate private inputs.

The [complete program check](../../proofs/ConfidentialTokenBurnFromNativeProgram.lean)
assembles a reference from the typed fragments and compares every decoded
instruction, including all operands, at all 669 positions. Thirteen changes
to point construction, the balance width and spender updates pass the earlier
checks and fail this comparison. The comparison covers decoded instructions.
Whitespace and object field order do not affect the result.

The theorem `checked_burn` combines this check with one satisfying assignment,
the Jubjub model, a matching owner secret and agreement of both incoming
copies. It derives the ledger projections, memo mask, both new openings and
the exact public debit. Oracle correspondence and complete source-to-ledger
preservation stay open.

In the other direction, the [private input constructor](../../proofs/ConfidentialTokenBurnFromPrivateInputs.lean)
takes two unsigned 128-bit values and three 32-byte vectors. It sets 278
distinct field wires, including the 180 intermediate packing results.
The [private tape proof](../../proofs/ConfidentialTokenBurnFromPrivateTape.lean)
derives the order of all 98 private inputs and satisfies 377 of the 669
rows without assuming a complete satisfying assignment. The public inputs,
other field wires, points, digests and exponents keep their previous values.
The private input constructor accepts any pair of in-range amounts.

The [debit constructor](../../proofs/ConfidentialTokenBurnFromDebitWitness.lean)
adds the public supply, negated debit and both differences. Across 390
distinct instructions, the assignment satisfies the selected constraints
exactly when the debit fits both the private balance and the supply.
The test covers zero, maximum values, a partial debit and an overdraft
against each balance separately. The public supply is an input here.

The [caller constructor](../../proofs/ConfidentialTokenBurnFromCallerWitness.lean)
computes the two hashes from separate private inputs and rejects an oracle
failure, wrong digest length or out-of-range byte. Given those successful
hashes, it assigns the public spender limbs, the equality checks and the
opening scalar. The same two debit bounds characterize satisfaction of
400 distinct rows. The [address comparison](../../proofs/ConfidentialTokenBurnFromCallerBinding.lean)
accepts an independently supplied address exactly when all 32 bytes equal
the identity digest. The same limbs occur at positions two and three of
the public input stream (zero based) and in the return value. Six tests
cover length, byte range, altered bytes and reversed limbs.

The [epoch constructor](../../proofs/ConfidentialTokenBurnFromEpochWitness.lean)
adds the requested and observed 64-bit counters, equality flag and byte
encoding. For valid hash outputs, the 414 selected rows hold exactly when
the two debit bounds hold and both counters match. Five cases cover zero,
the maximum counter and unequal counters in both directions.

The [counter setup constructor](../../proofs/ConfidentialTokenBurnFromCounterSetup.lean)
adds the owner and spender address rows and both initialization branches.
For a valid owner address and the two valid hash results, the same bounds
and counter equality characterize 457 rows. Given a well-formed stored
counter entry or its absence, the proof binds the two presence flags.
Four checks cover a missing owner, an empty owner map, an existing counter
and an unrelated spender entry.

The [ledger readers](../../proofs/ConfidentialTokenBurnFromLedgerCounter.lean)
obtain supply from a field cell in slot 6 and the previous counter from
the nested map in slot 8. Missing entries start at one. A wrong cell type,
an absent root or an overflowing successor fails. The supplied request
must equal the previous value plus one. Twelve counter cases and six
supply cases exercise these rules. The proof starts from the modeled
ledger vector. The source encoder below builds that vector from a source ledger.

The [record constructor](../../proofs/ConfidentialTokenBurnFromRecordInputs.lean)
populates the owner key, spender key, four input ciphertext points and all
eleven stored escrow fields. It sets the registration and escrow presence
flags for the successful circuit branch. Agreement with the ledger requires
a separate read. The [record proof](../../proofs/ConfidentialTokenBurnFromRecordCircuit.lean)
requires valid input points, successful coordinate decoding and a spender
key generated by the opening scalar. With these and the earlier input
assumptions, the same debit and counter conditions characterize 615 rows.
Input and return rows impose no additional field equation. Their values
still have to match the call and the public and private streams.

The [record reader](../../proofs/ConfidentialTokenBurnFromLedgerRecord.lean)
checks the registration map in slot 0, initialization field in slot 5
and nested escrow in slot 7. A successful read supplies both two-coordinate
keys and the eleven escrow fields in their circuit order. Twelve negative
cases cover missing entries, wrong kinds, invalid lengths and a cleared
initialization flag. The circuit still requires the point and key checks above.

The [randomizer constructor](../../proofs/ConfidentialTokenBurnFromRandomizers.lean)
computes three domain-separated hashes using the seed, owner, spender and
requested counter. Given valid 32-byte results, the nine added instructions
establish the digest limbs and scalar conversions for 624 rows in total.

The [curve constructor](../../proofs/ConfidentialTokenBurnFromCurveWitness.lean)
computes 25 point operations and two memo hashes. It checks every computed
point and compares the old and new spender openings with the claimed balance
and remainder. The [circuit proof](../../proofs/ConfidentialTokenBurnFromCurveCircuit.lean)
adds the final 45 rows and proves coverage of every index from 0 through 668.
The private input and debit proofs both use rows 8 and 9. The coverage count
includes each index once. The proof also binds the public and private streams
in the order required by the decoded program.

The [ledger-based constructor](../../proofs/ConfidentialTokenBurnFromCompleteWitness.lean)
derives the spender from the identity bytes and reads slots 0, 5, 6, 7 and 8
of the modeled ledger. Given the checked artifact, the Midnight field modulus
and successful reads and oracle preparation, `ledger_iff` proves the constructed
assignment satisfies the full circuit exactly when the debit fits the private
balance and public supply and the requested counter equals the prior counter
plus one. An absent counter starts at zero. Preparation checks both spender
openings, so this equivalence says nothing about inputs rejected earlier.
[`Forward.prepared`](../../proofs/ConfidentialTokenBurnFromForward.lean) shows
that preparation succeeds whenever the matching source call does.

With the Jubjub model, a matching owner secret and agreement of the incoming
copies, `debit` proves both output ciphertexts open to the remaining balance
and the supply wire falls by the same amount. A small additive test oracle
exercises a 7 to 4 balance change and nine rejection cases. The test supplies
no evidence about native cryptography.

The [source argument check](../../proofs/ConfidentialTokenBurnFromSourceArguments.lean)
compares the first binding of each of 13 names, including the UInt248 balance
before narrowing, both secrets and the seed. The proof derives the 26 argument
operations and their circuit observations. The test rejects a missing or
shadowed binding at each position and six altered values.

The [source encoder](../../proofs/ConfidentialTokenBurnFromSourceEncoding.lean)
builds the twelve-slot model from an initialized source ledger. It validates
keys, escrow records, supply and spend counters and carries the other seven
slots unchanged. The model rejects duplicate keys and noncanonical coordinates.
Four cases cover missing parents, missing spenders, an existing counter and
an exhausted counter. Eight malformed ledgers fail encoding.

Given successful encoding, matching call inputs, successful oracle preparation,
the checked artifact and the Midnight field modulus, the
[source run proof](../../proofs/ConfidentialTokenBurnFromSourceRun.lean)
uses a successful source call to establish both debit bounds. It matches the
caller, spender key, eleven incoming escrow fields and updated supply to the
constructed assignment.

The [counter trace](../../proofs/ConfidentialTokenBurnFromEpochTrace.lean)
isolates source effects 25 through 31 and proves the surrounding effects
preserve the counter tree. The [initialization proof](../../proofs/ConfidentialTokenBurnFromEpochInitialization.lean)
handles a missing owner, a missing spender and an existing counter.
The [source success proof](../../proofs/ConfidentialTokenBurnFromEpochSuccess.lean)
derives the exact increment, checks the UInt64 bound and identifies the
counter in the final source ledger. Under the encoding, read, call and oracle
premises above, a successful source run now yields a satisfying assignment for
all 669 rows and both streams. Neither debit bound nor the counter equality
is a separate premise. The [source artifact proof](../../proofs/ConfidentialTokenBurnFromSourceArtifact.lean)
derives the Impact operands under the same oracle assumptions.

The [history proof](../../proofs/ConfidentialTokenBurnFromEpochHistory.lean)
works directly over successful source calls for one owner and spender.
Given a well-formed starting path, an absent counter counts as zero.
After a nonempty sequence of consecutive burns the stored counter equals
the initial value plus the number of calls, including zero-value burns.
An immediate retry with the same pair and counter fails even with different
private inputs. At the UInt64 maximum no further burn for the pair succeeds.

The [artifact history proof](../../proofs/ConfidentialTokenBurnFromArtifactHistory.lean)
replays a list of successful delegated burns against one checked ZKIR program
and one decoded Impact plan. Calls may use different owners and spenders.
The first state must encode. At each source step the ledger read, witness
preparation and argument checks must succeed for the encoded input.
The model uses the source outputs and threads the actual machine ledger
and accumulated read trace through the sequence. Each step satisfies the
decoded circuit. The final ledger equals the encoded source successor, and
the supply decrease equals the sum of the requested amounts.

The [counter rejection proof](../../proofs/ConfidentialTokenBurnFromArtifactRetry.lean)
does not assume a successful source call. Given a stored counter and a
read resolving to the same spender, the modeled guard rejects stale or
skipped values. An exhausted counter prevents a successful read. These
rejections hold for arbitrary supplied outputs. The equivalence below
covers arbitrary satisfying circuit assignments.

### Delegated burn equivalence

[`iff_source`](../../proofs/ConfidentialTokenBurnFromExact.lean) relates native
acceptance to the source call in both directions. It has four premises:

- the ZKIR bytes pass `CurveCircuit.check`
- the Impact bytes pass `ImpactBytes.check`
- the entering source ledger encodes to the modeled roots
- the evaluation context uses the Midnight field modulus

For any hash function in the circuit relation, public and private input
tapes, prior read trace and final machine, these two statements are equivalent:

- **Native.** The ZKIR bytes decode, some assignment satisfies every row with
  those tapes, and the decoded plan reaches that machine from the encoded ledger.
- **Source.** Some typed arguments and spend counter have a successful ledger
  read, those tapes and a successful `burnFrom` call. The read checks the caller
  identity, both registered keys and the stored points. The next ledger encodes,
  and the final machine holds that encoding and the call's read trace.

[`native_to_source`](../../proofs/ConfidentialTokenBurnFromSoundness.lean)
gives more detail for one satisfying assignment and accepted plan. It
recovers the arguments and shows that witness preparation for them succeeds
and rebuilds the same assignment. It also gives the exact source outputs.
[`Forward.checked_execution`](../../proofs/ConfidentialTokenBurnFromForward.lean)
goes the other way. Unlike the successor theorem above, it derives successful
preparation from the source call.

Neither direction assumes a law of the hash or curve oracles. Both sides use
the same evaluation context, so agreement between those oracles and the native
primitives stays open. The debit theorems above still need the Jubjub model.

The plan names its operands and the circuit numbers its wires. The map between
them, [`Recover.wires`](../../proofs/ConfidentialTokenBurnFromRecoverLedger.lean),
is written by hand and is part of what the theorem says. Nothing derives it from
the compiler or the artifacts. The [generic theorem](#token-call-equivalence) relates
the same call without this map. Two checks support the map:

- `Exact.wires_built` proves that a constructed witness yields the operands of
  its typed arguments and ledger snapshot.
- The [native comparison](#delegated-burn-native-comparison) runs the plan from
  these wires in four cases and reaches the source successor each time. Changing
  any one of 26 wires that the plan compares makes the plan reject.

### Token call equivalence

One [generic theorem](../../proofs/ConfidentialTokenNativeExact.lean) covers any
entrypoint whose emitted bytes pass its `check`. The check decodes the circuit and
plan, finds the wires of each source expression and compares the result with the
source entrypoint. No wire map is written by hand. All sixteen entrypoints emit a
circuit, including `_move`. Fifteen are instances. The
[table below](#entrypoint-status) lists them. `mint` has its own theorem.

Each instance has the same four premises:

- the bytes pass `check`
- the entering source ledger encodes to 12 native slots
- the evaluation context uses the Midnight field modulus
- decoding affine coordinates, when it succeeds, returns those coordinates

For any hash function in the circuit relation, input tapes, prior read trace, returned
fields and final machine, these two statements are equivalent:

- **Native.** Some assignment satisfies every row with those tapes. The plan reaches
  that machine from the encoded ledger. The circuit's Impact groups equal the groups
  of the plan's operations. The operands of the return row are those returned fields.
- **Source.** The entrypoint succeeds from that ledger with those tapes. The next
  ledger encodes to 12 slots, and the final machine holds that encoding and the
  observed cells. The returned fields are those of the source return values. Each
  point argument decodes to itself.

Source means the typed program after elaboration. No general theorem relates it to the
text.

The direction from native to source needs only the first two premises. It concludes that
the next ledger encodes. The direction from source to native assumes it, as part of the
source statement. A source call whose next ledger has no encoding is therefore outside
the equivalence. No hash law is assumed.

The returned value is the account for `registerWithKey`, `sweep`, `approve`, `transfer`,
`_move` and `burn`, the spender for `transferFrom` and `burnFrom`, and the answer for
each read. `clearMemos` returns nothing, and its return row has no operands.

The host evaluates the plan over public values only, with one exception. `burn` and
`burnFrom` take the amount as a private input and disclose the new supply. Their plan
subtracts the amount on the host, so the theorem gives the host that input. The old and
new supply already reveal it.

The replay checks fresh artifacts and compares 38 calls with the native runtime. Each
case has concrete values for which all four premises hold. The comparison covers the
ledger before and after, both input tapes, the active transcript groups and the returned
values. Each getter that reads the ledger runs on two ledgers with different answers, and
the circuit refuses each answer on the other ledger. The replay then refuses every
changed artifact in this table.

| Call | Native cases | Changed plans | Circuits without a row | Changed Impact rows | Changed returns |
| --- | --- | --- | --- | --- | --- |
| `registerWithKey` | 2 | 531 | 313 | 142 | 141 |
| `sweep` | 3 | 1,201 | 373 | 248 | 173 |
| `transfer` | 3 | 2,324 | 676 | 504 | 263 |
| `_move` | 4 | 2,262 | 671 | 504 | 263 |
| `burn` | 2 | 833 | 510 | 182 | 227 |
| `clearMemos` | 2 | 457 | 318 | 135 | 1 |
| `totalSupply` | 2 | 76 | 6 | 12 | 2 |
| `isRegistered` | 2 | 114 | 15 | 34 | 4 |
| `balanceOf` | 2 | 569 | 52 | 68 | 49 |
| `pendingOf` | 2 | 569 | 52 | 68 | 49 |
| `computeAccountId` | 2 | 49 | 127 | 0 | 69 |
| `approve` | 4 | 2,958 | 705 | 446 | 273 |
| `allowance` | 3 | 1,344 | 110 | 112 | 309 |
| `transferFrom` | 3 | 4,533 | 929 | 845 | 375 |
| `burnFrom` | 2 | 2,856 | 659 | 523 | 275 |

The replay also adds one row to each circuit, in six ways. The pinned VM can refuse such a
row although its constraint holds: a comparison of an operand wider than its bit count, an
assertion of a value other than zero or one, or a conditional input on such a guard. The
check refuses all six for each entrypoint.

`clearMemos` returns nothing, so its one changed return row has an extra operand.
`computeAccountId` has no ledger operation.

Some rows can be removed without rejection: 4 in `registerWithKey`, `balanceOf` and
`pendingOf`, 6 in `burn`, 10 in `sweep`, `allowance` and `burnFrom`, 12 in `approve`,
`transfer` and `_move`, and 16 in `transferFrom`. They repeat equality checks that other
rows already make. The removal test skips them.

`check` runs as compiled Lean on fresh bytes, so its result is not a kernel theorem.
It compares the plan's `returns` section with the source declaration but does not
evaluate it. The plan's `state`, `constructor` and `circuit` sections are not decoded.
The Impact machine is a model without gas, caching or serialization. The check refuses a
circuit above 96 KiB and a plan above 160 KiB. The `transferFrom` files have 97,112 and
146,740 bytes, so its circuit is within 1,192 bytes of the limit.

These theorems relate two executions. They do not state that a call preserves amounts or
hides values.

#### Entrypoint status

"Exact" means the four premises and both directions above.

| Entrypoint | Theorem | Status |
| --- | --- | --- |
| `registerWithKey` | [`iff_source`](../../proofs/ConfidentialTokenRegisterNative.lean) | Exact |
| `mint` | [`mint_preservation`](../../proofs/ConfidentialTokenMintPreservation.lean) | Both directions, with more premises. See below. |
| `sweep` | [`iff_source`](../../proofs/ConfidentialTokenSweepNative.lean) | Exact |
| `transfer` | [`iff_source`](../../proofs/ConfidentialTokenTransferNative.lean) | Exact |
| `_move` | [`iff_source`](../../proofs/ConfidentialTokenMoveNative.lean) | Exact |
| `burn` | [`iff_source`](../../proofs/ConfidentialTokenBurnNative.lean) | Exact |
| `clearMemos` | [`iff_source`](../../proofs/ConfidentialTokenClearMemosNative.lean) | Exact |
| `totalSupply` | [`totalSupply`](../../proofs/ConfidentialTokenReadsNative.lean) | Exact |
| `isRegistered` | [`isRegistered`](../../proofs/ConfidentialTokenReadsNative.lean) | Exact |
| `balanceOf` | [`balanceOf`](../../proofs/ConfidentialTokenReadsNative.lean) | Exact |
| `pendingOf` | [`pendingOf`](../../proofs/ConfidentialTokenReadsNative.lean) | Exact |
| `computeAccountId` | [`computeAccountId`](../../proofs/ConfidentialTokenReadsNative.lean) | Exact |
| `approve` | [`iff_source`](../../proofs/ConfidentialTokenApproveNative.lean) | Exact |
| `allowance` | [`allowance`](../../proofs/ConfidentialTokenReadsNative.lean) | Exact |
| `transferFrom` | [`iff_source`](../../proofs/ConfidentialTokenTransferFromNative.lean) | Exact |
| `burnFrom` | [`iff_source`](../../proofs/ConfidentialTokenBurnFromNative.lean) | Exact |

`mint` takes its arguments as root inputs of the circuit, which the generic decoder
refuses. Its theorem also assumes a well-formed credit history for the recipient, room
in the memo list, a supply cell within UInt128 and a second coordinate law. It relates
the circuit's transcript groups to the plan's operations. Its native side also contains
the `Matched` condition: the witness wires for the initialized flag, the recipient's key
and pending ciphertext, the next epoch, the supply, and the presence of a memo list and an
epoch must equal the values in the entering source ledger. The instances above have no
such condition. See the
[mint proof](mint-proof.md).

Earlier theorems for `burn` and `burnFrom` in
[ConfidentialTokenBurnSoundness.lean](../../proofs/ConfidentialTokenBurnSoundness.lean) and
[ConfidentialTokenBurnFromExact.lean](../../proofs/ConfidentialTokenBurnFromExact.lean)
pair a satisfying assignment with a plan run. Their statements do not equate the
circuit's Impact groups with the plan's operations and do not name the returned caller.
The instances above do both. The earlier theorems remain because the history and debit
proofs use them, and the `burnFrom` one needs no coordinate law.

### Delegated burn native comparison

The [Rust driver](../../scripts/proofs/native/burn_from.rs) checks each native
execution against fresh ZKIR. For synthetic test accounts it also computes
the hash and Jubjub operations with Midnight primitives and checks the
resulting ciphertexts and owner memo against the actual escrow record.
The [Lean replay](../../scripts/proofs/BurnFromNative.lean) uses those finite
oracle tables to run the source entrypoint, construct the witness and
execute the decoded Impact plan. An unlisted oracle call fails.

| Amount burned | Escrow before and after | Supply before and after | Counter | Active groups | Active fields |
| --- | --- | --- | --- | --- | --- |
| 0 | 5 to 5 | 12 to 12 | 1 | 93 | 430 |
| 2 | 5 to 3 | 12 to 10 | 1 | 93 | 430 |
| 3, following 2 | 3 to 0 | 10 to 7 | 2 | 84 | 393 |
| 5 | 5 to 0 | 12 to 7 | 1 | 93 | 430 |

Every case compares 39 public and 98 private input values, all 93 activity
positions, the active groups and their field order, the caller, the updated
counter, supply and eleven escrow fields. The second call consumes the first
call’s updated ledger and read trace. Each immediate retry fails in the model.
Eight negative checks substitute escrow, private inputs, public inputs,
active groups, the skip schedule or caller, or remove hash or negation support.

The fixture contains synthetic inputs only. The replay creates the file in
its private scratch directory and removes the directory on exit. The source
uses placeholders for unrelated state. The comparison covers four observed
cases, not all possible oracle inputs, the entire Rust ledger or proof
verification. The Lean successor theorem still assumes common oracles.

Run the following command from the checkout root. The script builds the
proofs in a temporary directory and uses the shared dependency caches.

```sh
NOCTIUM_BURN_FROM_PROOF_SRS="$PARAMETERS/bls_midnight_2p16" \
  bash scripts/proofs/replay-confidential-token-transfer.sh
```

The replay also verifies proofs offline. The
[native check](../../scripts/proofs/native/burn_from_proof.rs) validates the
parameter digest and registers a freshly generated verifier in a synthetic
contract state. The ledger assembles the two consecutive burns in one
unfunded intent with separate random commitment openings. Reversing the
calls fails the state continuity check. Each attached V4 proof verifies
against the ledger's 432 public fields, including
the binding input, communications commitment and 430 scheduled fields.
The prover and ledger agree on every field. Both proofs fail under a
different intent commitment or a zero binding. Swapping statements fails
in both directions. Changing either header field,
the written supply or the first field of any of the nine skipped groups
also fails. These checks exercise the native verifier outside Lean.
They do not establish a deployed verifier identity or a finalized receipt.

The decoded fresh ZKIR must equal the checked native program. The retained
Impact metadata gives the circuit file name, which fresh embedded circuit
metadata omits. The proof checks the exact operation sequence, read type,
return binding, and target identity in both forms.

All sixteen reference circuit entrypoints and the constructor metadata path
are present. Nominal result layouts and composition remain open. The completed
localnet scenario now exercises every entrypoint with native proofs and receipts. Constructor execution is off chain,
without a constructor proof on the ledger. Mint is the ungated public-supply
benchmark operation, not a production issuance policy. The default replay
uses the native checker. Neither replay deploys a contract.

## Native host and staged installation

`runtime/examples/confidential_token_localnet.rs` drives the sixteen-operation
contract through native Rust witness callbacks, proving, DUST funding, signing,
submission and finalized receipt checks. Each accepted private journal commit
provides the opaque state token for the next operation. Input candidates come
from the preceding verified receipt state.

```sh
cargo +1.100.0 run --manifest-path runtime/Cargo.toml \
  --features localnet \
  --example confidential_token_localnet -- HOST_CONFIG.json
```

The host config selects `endpoint`, `policy`, `bundleIndex`,
`bundleIndexSha256`, `parameterCache`, `parameterSource`, `journalDirectory`,
`approveLocalDevelopment` and `waitSeconds` (1–300). The bundle index contains
one object per entrypoint, with `name`, `directory` and `manifestSha256`.
Assemble each source-generated circuit, plan and optional witness sidecars with
matching native keys, compiler metadata, profile and native
toolchain manifest using `noctium-bundle assemble`. Pin the index digest and
every manifest digest externally. Populate the explicit parameter cache with
the verified public SRS and native DUST material before running the host.

The localnet rejected installing all sixteen keys in one deployment because its
transaction weight exceeded the normal extrinsic limit. The host deploys eight
keys, then installs the remaining eight through a signed native maintenance
update. It rotates the temporary authority from key A to caller-selected key B
with a second signed update, then B locks maintenance with an empty committee
and threshold one. The SDK rejects a stale A rotation attempt before submission
and retains the current state token. Calls stay blocked until the complete
authenticated verifier map and locked authority match the intended contract.
Pure circuits retain an empty guaranteed transcript, as required by native
ledger sequencing.

`WitnessContractTarget::from_staged_state_config` and
`start_installation_client` expose verifier staging. The new
`start_authority_rotation_client` exposes the signed A-to-B replacement.
Recovery uses
`restore_deployment` and `recover_client` with trusted durable journal records,
then reobserves finality and acknowledges the private CAS before issuing a new
state token. The example accepts paired `deploymentAttempt` and `resumeAttempt`
identifiers for recovery. Its scripted scenario starts from the beginning, so
these fields do not resume midway through the token scenario.

This example accepts only the isolated development genesis in the
[localnet guide](../../scripts/localnet10/README.md). Wallet and bootstrap signing
secrets are public fixtures. The plaintext callback decrypts the actual witness
request and searches fixture amounts up to 64. Each seed request receives fresh
host entropy. These callbacks demonstrate the host boundary and require a real
wallet implementation for production use. The complete scenario makes 17
calls across all sixteen entrypoints. A finished run on Ledger 10 needs evidence.

This chain scenario approves three once. Approval refund and replacement retain
their separate native checker evidence described above.

The staged install, A-to-B rotation and final lock need evidence on Ledger 10.
The scenario covers this single-key rotation flow and does not qualify general
verifier-key or IR maintenance equivalence.
