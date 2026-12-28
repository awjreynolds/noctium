# The ticket pair: one theorem, one ledger receipt

> Some results on this page are not confirmed for the current target, Ledger 10.1.0.0-rc.2 with ZKIR 4.0.0-rc.2. They were recorded with an earlier compiler build or an earlier Midnight version, or still need a review. The version of a result is known only where the page names it. The [open list](../compatibility/pending-evidence.json) names each one.

The exercise now checks `count <= available` in `LooseQuota.take`. The circuit changed. Renew the ticket pair record with R9d-Ticket-pair before citing the receipt for this version.

The [exercise for issue 105](../development/exercises/composition.md) certifies a booth
and a quota separately and proves a joint invariant for them. This page records
what happened when that exact pair ran on a development ledger. It keeps three
things apart: the theorem, the link from the theorem to the deployed bytes, and
the receipt.

The contracts are the project's own [reference solutions](../../tests/exercises/reference).
No independent team wrote either half. The chain was a disposable local node
with a public development wallet. This evidence closes no release gate.

## The theorem

These statements quantify over every certified pair, or over every state and
call. None of them mentions a ledger run.

| Statement | Says |
| --- | --- |
| [`Joint.invariant`](../../tests/exercises/reference/Joint.lean) | A committed sale keeps tickets sold plus tickets left constant, if two different counts never share a commitment |
| [`invariant_or_collision`](../../scripts/proofs/TicketPairReceipt.lean) | A committed sale keeps the sum, or its own two calls are a hash collision |
| `Joint.misrouted` | A callee at another address never commits |
| `Joint.loose_uncertified` | The other supplier's `LooseQuota.take` cannot have the callee certificate |
| `loose_sound` | `LooseQuota.take` does have a certificate for a weaker guarantee: the balance covers the count, and does not change |
| `emitted_sale` | The emitted circuits of the booth and the quota accept a sale exactly when both calls are in range and the certified pair commits it. A sale they accept keeps the sum, or its two calls are a hash collision. Each prover may choose any private values, and each transcript may hold any operations of the two ledger models. The [premises below](#what-must-be-true-for-the-theorem-to-describe-the-ledger) remain |

Use the second statement for a real hash. The premise of the first covers every
opening and count. By counting, a hash into the field meets it only if it ignores
the opening, so the native hash does not meet it.

All statements rest on `propext`, `Classical.choice` and `Quot.sound` only.

## From the theorem to the deployed bytes

| Link | Booth | Quota and loose quota |
| --- | --- | --- |
| The certified operation, lowered again, gives the exact bytes of the circuit and the plan | Yes | Yes |
| A theorem ties the circuit to its source in both directions, if the native hash agrees with the model | Yes, by the [caller certificate](../../Noctium/Verification/CallCertificate.lean) | Yes, by the [preservation theorem](../../Noctium/Verification/ShippedCertificate.lean) |
| The verifier key on the ledger is the one generated from those bytes | Yes | Yes |
| The state on the ledger is rebuilt from the plan, the key and the totals | Yes | Yes |

Source means the typed program after elaboration. No general theorem relates it to the
text.

The byte comparison runs compiled Lean. It is a test, not a proof. So is the step
that decodes a deployed file. For the booth, the kernel itself checks the lowered
circuit against the source (`booth_checked`), and the replay requires the deployed
file to decode to that circuit.

### The booth's circuit

The booth claims a call, which the preservation theorem refuses. The caller
certificate translates the source on its own and compares the result with the
decoded circuit. It uses no fact about the compiler. For a circuit that passes:

- `accepted_iff`: the circuit is satisfied and its published operations run from
  the slots of a state to `nextSlots` with given claims exactly when the source
  runs with those claims to a state with those slots. A claim holds the callee
  address, the entrypoint hash and the communication commitment.
- `check_silent`: the circuit returns nothing, declares no output and requests the
  communication commitment. Returning the private opening fails the check.
- `accepted_unique`: no other claim or successor is accepted for the same inputs.
- `assigned_run`: a prover cannot leave the source types of the private inputs.
  Every satisfying assignment is a source run of the inputs it carries.

The kernel also checks one accepted sale of 12 (`emitted_booth_accepts`), that no
other claim or successor passes for it (`emitted_booth_fixes_the_claim`), and that
a sale past the counter's bound has no accepted execution
(`emitted_booth_refuses_overflow`). These examples use a stand-in hash that adds.

The certificate covers entrypoints with private `Native` or `UInt` inputs, cells of
type `Native`, `UInt` or `Bytes<32>`, and unguarded cell reads, cell writes and
claims. A caller may claim several calls. It refuses constraints, returns, call
arguments, `require`, guards, subtraction and a read of a cell after
its write. It also refuses a contract that declares any other state, such as a map,
even if the entrypoint does not touch it.
[This test](../../tests/CallCertificateScope.lean) checks a caller with two claims
and three of the refusals. It also requires the check to refuse a returned private
opening, a declared output and a missing commitment flag.

### The quota's circuit and the transcripts

The quota's certificate compares the deployed bytes with the output of the
compiler, whose rewrites have their own theorems. It then gives the same two
results as the booth's certificate:

- `checked_bytes_accepted_iff`: the circuit accepts a call exactly when the source
  runs to the same state and returned values.
- `checked_bytes_canonical`: the circuit keeps the private count within `UInt 32`,
  whatever the prover chose.

Both certificates speak of the operations that the transcript holds, whoever
produced them. The ledger gives a proof one flat vector of field elements, without
marks between operations. `flat_inj` proves, for each model of the ledger VM, that
the vector fixes the operations: the encoding of an operation says where it ends.
So the theorem does not assume that the Rust host follows the compiled plan. A host
that produces other operations of the model gets a transcript that the proof does
not fit. An operation outside the model is a premise in the table below.

### The admission check

The host also needs an admission check, because the ledger does not know about
certificates. The check compares the operation names, verifier keys and complete
states with the certified pair:

| Recorded pair | Result |
| --- | --- |
| Booth and its quota | Admitted |
| Booth and a second copy of the same quota | Refused: the booth stores another address |
| Booth and the loose quota | Refused: callee operation |
| A booth registered to the loose quota | Refused: callee operation |

A Rust host calls [`CertifiedPair::admit`](../../runtime/src/certified_pair.rs)
with both states and the callee's address before it approves a composed intent. It
also refuses a contract with a maintenance authority or a token balance. Each
difference has its own error, and the [library tests](../../runtime/tests/certified_pair.rs)
cover each one, including an older verifier key kept beside the certified key and a
circuit attached to the operation. The replay test calls the same function. The
check covers the states it was given, so a host must take them from the snapshot to
which the intent is bound. No C or SDK interface calls it yet.

## The receipt

The [record](ticket-pair-receipt.json) holds five deployments and the steps below.
The booth, the quota and the loose quota each ran as a separate process. Only
public offers and proofs passed through the coordinator. The booth's process
generated the opening and handed it to the other two through private files. It is
not in the record.

One accepted intent changed both contracts: 3 sold and 42 left became 15 sold and
30 left. The node installed exactly the states which the two owners had predicted.

The coordinator then funded, sealed and submitted each transaction below. The
node refused all of them, no block contains them and the contracts did not change.

| Step | What changed | Ledger rule | Node error |
| --- | --- | --- | --- |
| `mismatchedCallee` | The second call goes to the other copy of the quota, with its own valid proof | `ClaimedCallMissing` | 212 |
| `changedCount` | The quota call takes 1 instead of 12, with its own valid proof | `ClaimedCallMissing` | 212 |
| `changedTranscript` | The quota call keeps its commitment and proof, and lowers the balance by 1 | `InvalidProof` | 115 |
| `uncertifiedOperation` | The loose quota's own valid proof, sent to the certified quota | `InvalidProof` | 115 |
| `reversedOrder` | The same two calls and proofs, quota first | `CallSequencingViolation` | 219 |
| `callerAlone` | The booth call without the quota call | `ClaimedCallMissing` | 212 |
| `secondSale` | A valid sale, admissible until the first sale settled | `ReadMismatch` | 104 |

A call proof does not cover the position of the call, so both proofs in
`reversedOrder` still verify. Only the ledger's sequencing rule refuses it.

In one more step the booth's owner accepted a sale of 31, but the quota's owner
could not prepare its half with 30 left. The subtraction fails before a proof
exists, so nothing reached the node.

### Two intents the ledger accepts

| Step | Before | After |
| --- | --- | --- |
| `uncertifiedPair`: a booth registered to the loose quota sells 12 | 3 sold, 42 left | 15 sold, 42 left |
| `calleeAlone`: `Quota.take` with no booth call | 15 sold, 30 left | 15 sold, 29 left |

The first shows why the admission check is needed. Every ledger rule passes and
the sum still changes.

The second is a limit of the invariant itself. The theorem covers committed pairs.
`Quota.take` checks no caller, so anyone who can prove a count may lower the
balance and no booth records a sale. The sum of the two contracts is therefore
constant over sales, not over every ledger history. A contract that needs the
stronger property must authorize the caller of `take`.

## What must be true for the theorem to describe the ledger

`emitted_sale` states its premises about hashes, the matching claim and the initial
states as hypotheses. The others are not in any statement.

| Premise | Kind | What the replay adds |
| --- | --- | --- |
| The ledger applies both calls of an intent or neither | Ledger atomicity. `AtomicPair` assumes it | One accepted intent and seven refused ones |
| The ledger requires the claimed call, with the same address, entrypoint and commitment | Ledger rule. `Terms.pair` and `SaleAccepted` assume it | Three refusals |
| The ledger requires the caller before the callee | Ledger rule. The model has no call order | One refusal |
| The quota's proof ties its communication commitment to the count that it takes | ZKIR's own commitment rule. The decoded relation leaves it out, and `SaleAccepted` assumes it | One refusal, `changedCount` |
| Nobody finds two counts with one commitment | Cryptography | Nothing |
| The proof system accepts only true statements, and a verifier key fixes its circuit | Cryptography | Two refused proofs |
| The native hash equals the hash of the model, for Poseidon and for the transient hash | Native execution. `HashAgreement` and `Agreement` state it | The owners' hosts agree with the node. The Lean comparison takes the recorded commitment as given, because the opening is private |
| The native prover and verifier give each ZKIR instruction the meaning that [`NativeRelation`](../../Noctium/Verification/NativeRelation.lean) gives it | Native execution. The meanings were written by hand, not derived from the ZKIR source | A proof for every accepted step, and two refused proofs |
| The ledger checks each proof against the fields of the operations that it runs, encoded as [`CallMachine`](../../Noctium/Verification/CallMachine.lean) and `NativeState` encode them, and no other operation has the same encoding | Native execution. `CallMachine` has 12 operations and `NativeState` has 7. The encodings were compared with `onchain-vm` at `a2b3012` by reading. Other operations and values with alternative alignments are outside both models | One refused transcript, `changedTranscript` |
| The ledger VM runs those operations as the two models do | Native execution. The transitions were read from `onchain-vm` at `a2b3012`, not derived from it | Equal successor states for the recorded steps |
| Both contracts start in a state that their certificates cover, with 32 address bytes and totals within `UInt 32` | A hypothesis of `emitted_sale` | The admission check rebuilds both states |
| The Rust host turns a plan into the operations that its circuit publishes | Native execution. Needed to make a call. Safety does not need it for either contract, because the circuits fix the operations | A proof for every accepted step |
| Compiled Lean decodes the files and runs the quota's check correctly | Lean's compiler | Nothing |

A finite run can refute one of these premises. It cannot establish one.

## Check it

```sh
# No tools beyond Python.
python3 -B scripts/proofs/replay-ticket-pair.py --check
python3 -B tests/test_ticket_pair.py
# Proves the certificates, compiles the operations, generates their keys with the
# published zkir 4.0.0-rc.2 program and compares them with the record. Needs Lean, that
# program and the official parameters.
python3 -B scripts/proofs/replay-ticket-pair.py --audit
# A new chain and a new record, whose transactions are rechecked. Also needs Docker and Rust.
python3 -B scripts/proofs/replay-ticket-pair.py --live NEW_RECORD.json
```

The local Ledger 10 run recorded 17 steps. The sale reached block 20.
The independent replay checked 10 steps from the recorded bytes.

`--check` compares the record with fixed expectations. `--live` derives the calls,
the operation which proved each call, the successor states and the refusal reasons
from the bytes of its new record. It then alters that record in five ways and requires a
refusal each time. For refused transactions it skips the fee proofs and the
balance, because the record has no fee history. The node errors, block hashes and
the statement that no block holds a refused transaction come from the live run and
cannot be derived offline.

## Still open for issue 105

- Two teams who build and certify their halves without seeing each other's work.
