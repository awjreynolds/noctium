# Checking ConfidentialToken.mint

Run the local check from the repository root with the pinned Lean toolchain and Python 3.

```sh
scripts/proofs/replay-confidential-token-mint.sh
```

Set `NOCTIUM_PROOF_JOBS=4` to compile independent modules in parallel.
The default uses one worker. Each module keeps synchronous elaboration.
The replay checks the complete import list against the explicit module list
and removes its temporary outputs on exit.

The script rebuilds the example and proofs in a temporary import tree, ahead of cached proof modules. Each Lean process checks one module. The [replay driver](../../scripts/proofs/ConfidentialTokenMintReplay.lean) checks transitive theorem dependencies in the imported mint proof modules against propext, Classical.choice and Quot.sound. The replay builds the shared compiler once and emits ledger and witness files for all sixteen entrypoints twice, with default settings and with comparison reuse enabled. The [host checker](../../scripts/proofs/check-confidential-token-mint.py) pins seven files by SHA-256, checks the selected manifest entry and compares the witness relation and embedded binding. Altering any file or substituting the control file for the witness fails. File identity relies on the host, filesystem and digest implementation.

## Source result

[Operation](../../proofs/ConfidentialTokenMintOperation.lean) starts from a successful run of the actual second entrypoint. The [guarded split](../../proofs/ConfidentialTokenMintGuarded.lean) checks its name and preserves prefix errors. The compiler exposes the checked creditPending circuit for kernel reduction. No intermediate balance, successful subcall or circuit output appears as an assumption in mint_operation_success.

The source uses the native field modulus, a canonical UInt128 supply, a recipient binding and an amount binding. Successful evaluation bounds the amount and the sum. The proof derives the registered key and prior ciphertext from the ledger, follows the same random scalar through both ciphertext components and identifies the pending write. Other accounts retain their entries. The evaluator clears transaction-local unshielded queues before running effects.

For mint_recipient_credit, assume the registered key encodes the recipient secret, the old pending ciphertext decrypts to an amount covered by the entering supply, and the successful curve oracles obey the [group model](../../proofs/ConfidentialTokenMintDecryption.lean). The new pending ciphertext decrypts to the encoding of the old amount plus the supply increase. The decoded amount is unique within UInt128. This gives no discrete logarithm algorithm. The [integer witness](../../proofs/ConfidentialTokenMintWitness.lean) runs a concrete example from 21 to 22 with supply reaching the UInt128 limit. The toy oracles demonstrate consistent premises only.

[Two refusal proofs](../../proofs/ConfidentialTokenMintFailureFrame.lean)
track the modeled caller and token ledgers. A supply overflow discards the
staged count, pending balance, memo and epoch changes. In a second history,
two offers each succeed alone at supply 16. The winner raises supply to 17.
Refreshing only the competing offer’s supply check leaves a stale pending
ciphertext. The guard rejects the offer and preserves the winner’s entire
snapshot. Refreshing the pending values and epoch as well lets the second
offer commit at supply 18. The checked Impact plan matches all 15 reads
and 12 successor slots. Keeping epoch 6 instead of 7 still rejects the call.
The [linked replay](../../scripts/proofs/ConfidentialTokenMintLinkedSuccessor.lean)
also changes the entering supply without changing the operations. After 14
reads the modeled ledger holds staged memo, pending and epoch writes. The
old-supply comparison fails and execution returns no ledger.
These examples cover the source and decoded plan. Rust rollback and funded
settlement require separate evidence.

[History](../../proofs/ConfidentialTokenMintHistory.lean) assumes existing map roots with optional list and counter entries. Missing children default independently to an empty list and zero. The mint prepends the three circuit memo outputs and advances the counter by one. Old memo payloads receive no validation. [Examples](../../proofs/ConfidentialTokenMintHistoryExamples.lean) include a retained malformed payload, stale epoch and counter overflow. The [supply observer](../../proofs/ConfidentialTokenMintObserver.lean) recovers the amount by subtraction given two consecutive supply readings around one successful mint. This benchmark has no mint authority check.

## Native result

The [relation decoder](../../proofs/ConfidentialTokenMintRelation.lean) checks 317 typed instructions. The [Impact decoder](../../proofs/ConfidentialTokenMintImpactPlan.lean) checks 60 scheduled operations, 15 reads, nine guards and two call inputs. These checks cover specific projections. The host pins the complete files, including state and constructor metadata.

[Native meaning](../../proofs/ConfidentialTokenMintNativeMeaning.lean) models arbitrary assignments with explicit hash and curve oracles. The public tape ends with the old supply. The last six of 75 padded Impact groups encode the supply operations. [Supply equivalence](../../proofs/ConfidentialTokenMintNativeBridge.lean) relates source suffix success to existence of a satisfying assignment for 15 selected rows and an aligned VM trace for the last six operations. The checks reject a widened result, changed slot and altered amount reference.

[The exact layout theorem](../../proofs/ConfidentialTokenMintLayout.lean) joins the checked sections into one ordered program. [Read binding](../../proofs/ConfidentialTokenMintNativeReads.lean) checks the twelve state declarations and reconstructs the typed environment from three call fields and nineteen public fields. The [source input proof](../../proofs/ConfidentialTokenMintSourceInputs.lean) separately reconstructs the nine permitted source bindings, including the 32 private bytes.

[Native soundness](../../proofs/ConfidentialTokenMintSoundness.lean) starts with any satisfying assignment for the checked mint bytes. Under the shared evaluation oracles, matching initialized cell, recipient key, prior pending record, optional history, incremented epoch, available memo capacity and entering supply, the source call succeeds. The proof identifies the seven returned fields, new pending ciphertext, prepended memo, new counter, exact supply and unaffected accounts. It derives the successful circuit and guarded prefix. [Native balance](../../proofs/ConfidentialTokenMintNativeBalance.lean) adds the group assumptions to interpret the pending ciphertext. The model relies on field and point interpretation, hash semantics and the supplied call and read data.

[Transcript agreement](../../proofs/ConfidentialTokenMintTranscript.lean) compares the entire padded public statement with the evaluated Impact schedule. The source computes prior list and epoch presence from the state. Its success theorem does not authenticate those two flags on the native tape. An incorrect pair of matching epoch claims passes the assignment and transcript checks, then fails against the entering ledger in the [ledger controls](../../proofs/ConfidentialTokenMintLedgerControls.lean).

[Kernel replay](../../proofs/ConfidentialTokenMintReplayWitness.lean) constructs and checks complete assignments for four history cases using the deterministic example oracles. Each reaches the UInt128 limit. The kernel reduces all 317 constraints and checks the projected successor and fifteen reads. The four combinations of missing or present history entries use 55, 56, 59 or 60 active plan operations. Macro expansion and inactive padding yield 75 public groups in each case. The [machine](../../proofs/ConfidentialTokenMintImpactMachine.lean) starts from the encoded source ledger and omits gas, caching and serialization.

[Circuit equivalence](../../proofs/ConfidentialTokenMintCompleteness.lean) proves both directions for the exact declared nine source bindings. Given canonical entering supply, optional history and space for one memo, a source mint returns the specified outputs exactly when a satisfying assignment reconstructs the same inputs and binds the same seven outputs. The native side requires matching account observations and both history presence flags. The [oracle laws](../../proofs/ConfidentialTokenMintOracles.lean) require the pinned modulus, coordinate preservation and decoding of valid points. The witness construction uses the actual successful oracle calls. The relation excludes statements with an altered output, even when rebuilt to match the altered wires.

[Ledger preservation](../../proofs/ConfidentialTokenMintPreservation.lean) covers arbitrary entering ledgers accepted by the encoder. Given the circuit premises and an encoded entering state, source_execution constructs the assignment, transcript, active operations and encoded successor from a successful source call. The machine executes those operations and returns all fifteen reads in order. No prior assumption about encoding the successor is necessary. For specified outputs and an encoded successor, mint_preservation proves the converse as well. Both directions use one decoded ZKIR program and one decoded Impact plan.

[Processor transcript](../../proofs/ConfidentialTokenMintProcessorTranscript.lean) scans the decoded Impact rows for any satisfying assignment. It derives the active-only input tape, inactive zero padding, 75 skip entries and the 300-field public statement shape from the checked plan, with binding and commitment supplied separately. Focused controls reject an altered guard, input tape, padding or width. This proves the modeled Impact transcript interface. Agreement with the upstream Rust processor on every mint instruction remains open.

The encoder requires twelve slots, unique byte keys and valid entries across the four affected maps, including old memo payloads. It preserves unrelated values and omits transaction-local queues. Matching account reads, supply, epoch and presence flags remain explicit on the native side. The source examples with malformed history fall outside this projection.

### Comparison reuse and processor execution

The replay compiles the token twice on 3.2.1, first with the default range
and assertion passes and then with `--dedup-range-checks`. The second mode
also reuses identical comparisons. Mint has one less-than instruction.
The [comparison proof](../../proofs/ConfidentialTokenMintComparison.lean)
checks distinct ordered operands and widths in the default lowering.
For such instructions, the compiler produces the same plan and relation
with comparison reuse enabled. Lean rebuilds the relation, Impact plan,
witness binding and control program from the imported source and compares
all four files with both fresh builds. Mint shows no cost reduction.

The [comparison execution proof](../../proofs/ConfidentialTokenMintProcessorComparison.lean)
distinguishes an allocating Copy from an equality check. A retained comparison
checks both operand bounds and stores its result in write-once memory.
Accepted intervening rows preserve both operands and the result. A missing
source or occupied destination rejects the copy.

The [array theorem](../../proofs/ConfidentialTokenMintProcessorReuse.lean)
covers every replacement made by the production `reuseComparisons` pass.
Each recognized comparison must decode, and both runs use the same decoder
for the other non-Copy rows. For every initial typed state, both executions
reject or return the same complete state, including tape positions, memory,
Impact groups and skips. Unsupported rows can reject in both runs. This
result does not establish decoder coverage, cost savings or correspondence
with every upstream Rust instruction.

The [entrypoint theorem](../../proofs/ConfidentialTokenMintProcessorChecks.lean)
connects three accepted production lowerings of the same entrypoint.
The original array must pass the comparison check above. Each recognized
range or assertion must also decode to a check on the named wire with
the correct width or assertion condition. The default pass removes only
ranges covered by an earlier equal or narrower check and repeated assertions
on the same wire. With or without comparison reuse, the modeled execution
equals the unoptimized execution for every initial state. This result
concerns the instruction vector. Header and file identity need separate checks.

The [token replay](../../scripts/proofs/ConfidentialTokenRewriteChecks.lean)
checks these decoding assumptions with the scalar decoder and compares
the instruction arrays from all three lowerings for each of the sixteen
entrypoints. The default pass removes 226 of 6,159 original instructions.
All removals are range checks. Transfer and its internal move each lose 43,
burn loses 21, approve loses 51, transferFrom loses 41 and burnFrom loses 27.
No repeated assertion was removed. These counts measure instructions,
not proving time. The check does not require the scalar decoder to execute
every row of the token's cryptographic operations.

The [BoundedScalars replay](../../proofs/BoundedScalarsProcessorReuse.lean)
starts with 37 unoptimized instructions. Two redundant range checks drop
out. The default and opt-in lowerings match all 35 instructions in their
respective fresh builds. The opt-in pass replaces two of five comparisons
with copies. All three modes accept sums 0, 255 and 510 with the expected
eight Impact groups. They reject a wrong sum, stale ledger read, oversized
private input and out-of-range result. Four synthetic controls add checks
before the output. The compiler removes a duplicate assertion and a wider
range check. A different assertion and a narrower range check survive
and reject the 510 case.

The [source-to-processor proof](../../proofs/ConfidentialTokenMintCompilerImpact.lean)
uses the witness from the successful source call for both the ledger update
and the comparison build's [modeled Impact run](../../proofs/ConfidentialTokenMintRustImpactCompleteness.lean).
Given the source assumptions above and the checked artifacts, the model
consumes exactly the active fields and emits 300 public fields and 75 skip
positions. A changed, missing or extra active field rules out a finished run.
This theorem takes the binding and communication commitment as inputs.

The [ledger preview proof](../../proofs/ConfidentialTokenMintPreview.lean)
derives the two header fields. The binding uses serialized metadata and
previewed costs and lengths. The commitment uses the agreed nonzero
opening and mint arguments and matches the caller's claim. For any split
of the active groups across the two call transcripts, a successful
preview and serialization yield the same 300 fields as the modeled
Impact run. This requires the caller agreement, cryptographic oracles,
correct native metadata and the active operation grouping. The proof
does not establish where the host obtained the metadata.

The [memory replay](../../proofs/ConfidentialTokenMintProcessorReplay.lean)
starts with the partial memory from a finished typed run. Every active
operand resolves there. Inactive rows retain their skip positions even
when their payload wires are absent. The controls distinguish an absent
active wire from an allocated zero. This result covers the modeled
Impact branch. Other upstream Rust instructions need separate proofs.

The [input cursor proof](../../proofs/ConfidentialTokenMintInputCursors.lean)
links those active fields to the public and private input streams. For
one fixed successful typed run, replay through final memory accepts exactly
the three original streams, in order and with no extra fields. The proof
derives allocation of every input wire. A missing wire differs from a stored
zero. The [active field proof](../../proofs/ConfidentialTokenMintPartialImpact.lean)
requires no values for inactive payloads.

The model covers decoded, unguarded, single-field inputs and the Impact
branch. A short stream has no successful replay. The model makes no claim
about Rust error handling for a short slice. Each of the four native
histories checks the replay against the proof's public fields and skips,
then changes, removes and appends a field in each stream. A different
successful execution with different memory lies outside this uniqueness result.

The [byte proof](../../proofs/ConfidentialTokenMintByteBits.lean) expands
32 little-endian bytes with masks 1 through 128. The
[field proof](../../proofs/ConfidentialTokenMintRustBits.lean) shows the
high-bit scan succeeds exactly when the value fits, and the reverse fold
reconstructs the canonical field value. For any row list with accepted
widths (1 through 248), the [processor proof](../../proofs/ConfidentialTokenMintBitProcessor.lean)
replaces ConstrainBits and LessThan with these operations and preserves the
entire typed result, including rejection. All other instructions keep their
typed semantics. This assumes canonical field encodings, numeric field
ordering and the decoder's write-once wire discipline.

The history replay uses this byte-level path for each finished run. Its
Lean controls exercise the last fitting and first overflowing values,
equal operands, both comparison directions and overflow on either side at
each supported width. The [Rust controls](../../scripts/proofs/native/history.rs)
also call the pinned VM directly at every width. Separate circuits exercise
the bound and the comparison. The comparison circuit publishes its result
through Impact. Adjacent values across the top bit test bit order, and
overflow on either side must reject both possible result bits. These are
preprocessing checks. The four mint histories also verify native proofs.

Run the Rust checks alone without proving parameters from the repository root.

```bash
source scripts/noctium-dev-env.sh
python3 -B scripts/proofs/run-native-assurance.py confidential_token \
  confidential_token_mint_bit_widths -- --ignored --exact --nocapture
```

The [scalar proof](../../proofs/ConfidentialTokenMintRustScalar.lean)
adds native field addition, multiplication, TestEq, ConstrainEq,
ConstrainToBoolean, Assert and CondSelect. The model uses modular field
arithmetic and requires both selection operands, even when only one is
chosen. With write-once outputs, the combined scalar and bit model
preserves the entire typed result for supported widths, including failure.
For every accepted run, replacing the four new result writes with map
insertion gives the same final state. An occupied destination demonstrates
why map insertion alone does not enforce the decoder's SSA rule.

The [write proof](../../proofs/ConfidentialTokenMintRustWrites.lean)
extends insertion to both input streams, comparison, scalar conversion,
encoding, hashing and digest extraction. For supported widths, every
accepted checked run keeps its final state after replacing all result
writes with insertion. The proof covers successful runs only.

The [tagged memory proof](../../proofs/ConfidentialTokenMintTaggedMemory.lean)
shows one map suffices between instructions. Each entry carries a field,
exponent, point or digest. The [decoder proof](../../proofs/ConfidentialTokenMintDecoderSSA.lean)
derives uniqueness of all destinations and header names from a successful
JSON decode. Both outputs of a coordinate or digest split enter the same
namespace. The [width proof](../../proofs/ConfidentialTokenMintDecoderWidths.lean)
uses the native JSON guards to establish a width of 1 through 248 for every
range check and comparison. The replay tests reject widths 0 and 249 for
both instructions. The [step proof](../../proofs/ConfidentialTokenMintWireStep.lean)
shows each accepted instruction writes only declared destinations and
keeps the four types separate.

The history replay starts with the three header fields and no other
bindings. The decoder and checked execution together
imply the tagged replay recovers every typed lookup, input tape and Impact
group. Replay needs no additional width or occupancy scan. Instructions still read typed
projections of the map. A caller supplying extra initial bindings would
need a separate argument for those names.

The history replay collects oracle responses using scalar map insertion, then
runs the checked model with the collected responses. The
[oracle proof](../../proofs/ConfidentialTokenMintOracleStep.lean) shows
each successful step keeps its exact successor as the response table grows.
The [collector](../../proofs/ConfidentialTokenMintProcessorCases.lean) checks
every previous answer after each request. It rejects conflicting repeats
and lost responses. The collector supplies a proof of the whole run under
the final table. Its final state equals the checked replay across all memory
lanes and tapes.

For every point returned by generation, multiplication or addition, replay
asks the pinned constructor to read the coordinates back. It records the
returned pair and requires an exact match. The finite table check covers
every admitted coordinate pair, all three point operations and all hash
outputs, including unused results. The Lean theorem `qualified_laws`
derives the five interface laws for this table. Missing requests return
errors. A consistently wrong arithmetic result or a wrong 32-byte digest
still requires an independent check of the underlying implementation.

Run the 27 direct VM scalar checks separately with

```bash
python3 -B scripts/proofs/run-native-assurance.py confidential_token \
  confidential_token_mint_scalar_controls -- --ignored --exact --nocapture
```

The [Jubjub conversion proof](../../proofs/ConfidentialTokenMintJubjubConversion.lean)
follows the 32 native bytes into a zero-padded 64-byte buffer. It packs
eight little-endian limbs, reduces the resulting integer modulo the subgroup
order and reconstructs a single native field from the 252 scalar bits.
The round trip preserves a value exactly when the value is below the order.
For a satisfying checked mint, the supply constraints bound the amount to
UInt128. The theorem `mint_amount_exact` therefore identifies the value of
the generator exponent `%v9` with the full `%input_value`.

The model assumes the field library implements modular reduction.
The Rust checks run the pinned conversion and Encode instructions on 27
values, including the eight nonzero multiples of the subgroup order in
the native field and both neighbors of each multiple. Impact must accept
each expected residue and reject a changed field. Run these checks alone with

```bash
python3 -B scripts/proofs/run-native-assurance.py confidential_token \
  confidential_token_mint_conversion_controls -- --ignored --exact --nocapture
```

### Jubjub points

[RustPoint](../../proofs/ConfidentialTokenMintRustPoint.lean) models point
construction, coordinate extraction, generator multiplication, variable
point multiplication and addition. For supported rows, every successful
checked run yields the same final state when point instructions use map
insertion and only coordinate construction checks subgroup membership.
The proof relies on the membership and group operations supplied by the
evaluation context. It does not prove the curve library correct.

For arbitrary rows the implication runs one way. If both coordinate outputs share a name,
the insertion model keeps the second coordinate and the checker rejects
the instruction. The mint decoder requires distinct output names.

The pinned VM tests cover identity, inverses, zero and nonzero exponents
and 40 changed output coordinates. Run them with

```bash
python3 -B scripts/proofs/run-native-assurance.py confidential_token \
  confidential_token_mint_point_controls -- --ignored --exact --nocapture
```

#### Coordinate admission

The native `check` accepts some pairs that the Lean predicate
`Noctium.Jubjub.pointValid` rejects. On ZKIR revision `7a51b33` with
`midnight-circuits` 7.3.0, `from_coordinates` recovers the point from y and
the lowest bit of x. It ignores the rest of x and stores the recovered
point. For the generator `(x, y)`, the pair `(x + 2, y)` stores the
generator and `(x + 1, y)` stores its negation. An earlier version of this
page reported such an acceptance without recording the pair or revision.

A verified proof still requires exact coordinates. The circuit constrains
both inputs to equal the constructed point, and proofs for changed pairs
fail verification. Noctium's compiler also reads each constructed point
back and compares both coordinates, so `check` rejects changed pairs in
compiled contracts.

| Pair | `from_coordinates` in `check` | Verified proof | Typed point input, Noctium host and stored cell | Lean |
| --- | --- | --- | --- | --- |
| Subgroup point or identity | Accept | Accept | Accept | True |
| Wrong x for the y of a non-identity subgroup point | **Accept, store the recovered point** | Reject | Reject | False |
| Even nonzero x, y = 1 | **Accept, store the identity** | Reject | Reject | False |
| Odd x, y = 1 | Reject | No proof | Reject | False |
| Off the curve, other rows excluded | Reject | No proof | Reject | False |
| Order 2, 4 or 8, or a subgroup point plus order 2 | Reject | No proof | Reject | False |

"No proof" means the pinned prover stops at the same check before it builds
a proof. For these rows the circuit's own rejection rests on reading its
constraints: it proves the point is eight times a point on the curve.

Compressed encodings follow separate decoders. The ledger byte decoder and
the `from_bytes` instruction reject an unreduced y and an identity with
its sign bit set. The upstream ledger library's typed value decoder has the
same tolerance for a changed x as `from_coordinates`. Noctium's host does
not use it to admit contract inputs or stored cells.

The Lean model describes admission by exact membership, so it does not
describe an isolated `from_coordinates` in `check`. The mint theorems keep
their premises. For every tested pair, the coordinate law in `OracleLaws`
holds when the context uses `Noctium.Jubjub.pointValid`. It fails if VM
acceptance alone defines membership. The history replay avoids this by requiring the
returned pair to match the request.

Run the controls with

```bash
NOCTIUM_JUBJUB_CONSTRUCTION_PROOF_PARAMETERS=/path/to/bls_midnight_2p6 \
  cargo +1.100.0 test --locked --manifest-path runtime/Cargo.toml \
  --no-default-features --features zkir-321 \
  --test jubjub_coordinate_admission -- --include-ignored
```

### Hash inputs and digest fields

[RustDigest](../../proofs/ConfidentialTokenMintRustDigest.lean) proves
how the model packs a 32-byte digest into two fields. The first holds
the low 31 bytes in little-endian order. The second holds the last byte.
Reconstruction recovers every valid digest.

For a fixed mint input layout, `hashBytes_injective` recovers the original
operands from the bytes before hashing. A Bytes32 input takes the high
field first. The mint decoder enforces the operand count because the native
parser alone accepts trailing fields. The proof assumes SHA-256 as an oracle
and makes no collision claim about its output.

The pinned VM checks nine examples across six layouts, 27 changed outputs
and four invalid input pairs. The expected hashes use the same SHA-256
library with independently assembled input bytes. Run the checks with

```bash
python3 -B scripts/proofs/run-native-assurance.py confidential_token \
  confidential_token_mint_digest_controls -- --ignored --exact --nocapture
```

Production cryptography and settlement require separate evidence. The
manifest marks this build as non-deployable. See [native integration](confidential-token.md).

### One accepted processor run

[packed_mint](../../proofs/ConfidentialTokenMintProcessorStatement.lean)
starts from a successful run of the tagged insertion model with all three
tapes consumed. It derives the checked execution needed for the same
credit, supply, public statement and atomic transition conclusions below.
Initial memory contains only header fields. Account, artifact, admission,
caller, preview and encryption premises still apply.

The [agreement theorem](../../proofs/ConfidentialTokenMintVMReverse.lean)
proves both models return the same result, including rejection, for a
successfully decoded mint with separate, valid initial entries confined to
argument names. The decoder supplies fresh names and width bounds. The
[value invariant](../../proofs/ConfidentialTokenMintVMValues.lean) carries
point and digest validity through each checked step.

The proof assumes admitted coordinates reconstruct the same point,
successful generator, product and sum operations return valid points for
valid inputs, and successful hash calls return 32 bytes. These are laws of
the evaluation context. Each successful history replay proves these laws
for its own recorded table and uses the agreement theorem to derive the
tagged result. The four examples do not establish these laws for arbitrary
Rust inputs. The [coordinate controls](#coordinate-admission) record where
native admission differs from the model.

[checked_mint](../../proofs/ConfidentialTokenMintProcessorStatement.lean)
starts from a successful typed execution of the checked mint program.
The [schedule](../../proofs/ConfidentialTokenMintProcessorSchedule.lean)
recovers the active tape, 298 padded fields and 75 skip positions.
The [caller comparison](../../proofs/ConfidentialTokenMintPreviewClaim.lean)
packs the recipient and amount from the same assignment. Matching the
opening and both arguments gives the same hash input as the caller.
The proof makes no inference from equal digests to equal private inputs.

The [transition](../../proofs/ConfidentialTokenMintProcessorCredit.lean)
reconstructs the source inputs, instantiates the decoded Impact plan and
executes the resulting operations on the encoded entering ledger. Its
successor agrees with the source call. In the atomic pair model, accepting
a fresh intent increments the issuance count once. Supply and pending
credit both rise by the caller's amount. Rejection leaves the entering
snapshot unchanged. Reusing the identifier leaves the resulting snapshot
unchanged.

The [two-processor proof](../../proofs/ConfidentialTokenClaimBinding.lean)
reads the caller's 34 private fields and checks byte and amount bounds.
It proves the four hash operands in final memory equal the opening, high
recipient byte, packed low bytes and amount, without modular wraparound.
Comparing those operands with the mint opening and three checked arguments
is equivalent to agreement on the opening, recipient and amount.
A mismatch leaves the atomic snapshot unchanged for either decision,
even if two inputs share a hash. A match gives the transition above when
the native and source hash observations agree at this input.

The offline fixture compares private operands directly. Separate funded
owners keep their inputs private, so the model's private comparison
does not follow from the public receipt. The model also assumes authentic
call order, destination, prior ledger reads and membership flags. The flags distinguish
an absent epoch from a stored zero. It also requires the matching key,
bounded prior balance, curve model and successful preview and serialization.
The [linked replay](confidential-token.md#offline-proofs-for-one-linked-intent)
tests one native execution. The [funded replay](confidential-token.md#funded-cross-contract-mint-on-localnet)
matches each owner's reconstruction against the frozen draft and both
attached calls in a transaction finalized on the local development network.
The [reviewed settlement theorem](../../proofs/ConfidentialTokenReviewedSettlement.lean)
characterizes a change in the atomic snapshot. Given successful processor
runs, the entering account and route, and the stated hash assumptions,
the decision must accept a fresh intent matching the reviewed identifier,
both endpoints and their order. The public claim and private operands
must also match. These conditions suffice for a change. The resulting
snapshot records the identifier, increments the caller once and increases
supply and recipient credit by the requested amount. Replay has no effect.
The host supplies authenticated endpoint identities and the decision.
General Rust equivalence and public deployment remain separate obligations.

## Offline verification

Export `NOCTIUM_MINT_PROOF_SRS` to the local official bls_midnight_2p15 file. The [native test](../../scripts/proofs/native/mint.rs) pins its SHA-256 and the emitted mint relation, Impact plan and witness control. With the locked Rust dependencies cached, run the following from the repository root.

```bash
(
set -eu
source scripts/noctium-dev-env.sh
lake build Noctium:shared Noctium.Cli Noctium.Compiler Noctium.Frontend
mkdir -p build/experiments
NOCTIUM_MINT_ARTIFACTS="$(mktemp -d "$PWD/build/experiments/mint-native.XXXXXX")"
export NOCTIUM_MINT_ARTIFACTS
trap 'rm -rf -- "$NOCTIUM_MINT_ARTIFACTS"' EXIT
lake env lean --run NoctiumMain.lean compile examples/openzeppelin/ConfidentialToken.lean \
  --target profiles/midnight-ledger-9-zkir-3.2.1-target.json \
  --emit ledger --emit witness --output "$NOCTIUM_MINT_ARTIFACTS"
python3 -B scripts/proofs/check-confidential-token-mint.py --artifacts "$NOCTIUM_MINT_ARTIFACTS"
python3 -B scripts/proofs/run-native-assurance.py confidential_token \
  confidential_token_mint_proves_and_binds_native_statement -- --ignored --exact --nocapture
)
```

The second mint advances supply from 10 to 17. The test constructs the 300 public fields independently of the prover from the binding input, communication commitment, 67 active groups and eight zero-padded groups. The verifier accepts the proof and rejects changes to the commitment, padding or final supply. Key generation takes place locally. This offline example supplies no deployed verifier identity or finalized receipt. A separate [funded localnet run](confidential-token.md#funded-cross-contract-mint-on-localnet) checked a composed mint against both finalized contract states.

Run `NOCTIUM_MINT_PROOF_SRS=<official-K15-SRS> bash scripts/proofs/replay-mint-processor-histories.sh` to replay all four memo and epoch presence combinations using the comparison-enabled build and the pinned upstream ZKIR processor. Each history produces a 300-field public statement, matching activity positions and a verified K15 proof for supply 17. The focused controls reject a stale epoch, changed pending read, swapped binding and commitment, and changed public supply. The replay compares the prover's complete public field vector and 75 skip positions with the independently built Impact statement. It writes the call header, three distinct ordered transcript streams, active groups, and proof outputs into temporary JSON cases. The replay prints public summaries, hashes and stream lengths. The exit trap removes temporary cases, including private inputs.

The same replay now runs the decoded 317 rows in Lean for all four cases. Lean computes scalar wires and sends only Jubjub and SHA-256 requests to a local sidecar built from the pinned zkir-321 off-circuit primitives. An explicit `Admission` binds the three header fields and all ordered tapes. Each finished Lean run consumes its tapes and matches the Rust prover's 300 fields, 75 skip positions and every padded Impact group. Mutations of an oracle response, an active field and each tape's length reject. The sidecar and its JSON serialization remain a trusted bridge. This concrete agreement does not prove a universal Rust VM refinement or compiler preservation.

The four diagnostic histories use a zero binding input and zero opening.
The [linked intent replay](confidential-token.md#offline-proofs-for-one-linked-intent)
checks the proof pair against ledger-derived inputs in a separate
unfunded transaction.

## Clean local network replay

On 2026-12-16 the full checker passed on a clean checkout of
`1308c45ceff83c50cea7bf732c09f896c4bf9462`. The run rebuilt the source
proof, checked four K15 processor histories, emitted fresh artifacts and
ran a disposable development network. The token and caller deployments
finalized at heights 11 and 14. Registration followed at 18 and
the linked caller and mint operation at 23. The observer checked
the installed verifier keys against both authenticated bundles and
the two final contract states. All five subprocesses exited
successfully. The canonical public report SHA-256 was
`1d5a7c82944422a7e2419fa88e1c95301d1c8cb4bbf0b0d2674121b74f6b7781`.
The report excludes raw receipts and private history payloads.

The later [funded replay](confidential-token.md#funded-cross-contract-mint-on-localnet)
at `82cfcfb4` checked the sealed statements and both V3 proofs directly.
That run focused on the funded observer and did not repeat the four histories.

On the qualified development host, run the following in a clean checkout
at the repository root or directly under `build/worktrees/`. The local
environment needs the pinned development images, the reviewed ZKIR tool,
the three authenticated mint bundles and the official proof parameters.

```bash
source scripts/noctium-dev-env.sh
export NOCTIUM_MINT_PROOF_SRS="$HOME/.cache/midnight/zk-params/bls_midnight_2p15"
python3 -B scripts/proofs/check-confidential-token-mint-case.py --full
```

The [case file](confidential-token-mint-case.json) records the historical
basis. Its default check leaves a new revision pending. Only a successful
full replay supplies the local network observation for the tested revision.
Heights and report digests vary between independent networks.

On 18 December 2026, the full development run at clean revision
`1468616c3f7e4d94f84ceb48b2b485268dcaa829` finalized the token and caller
deployments at blocks 22 and 25. Registration finalized at 29 and the
linked call at 34. Lean and Rust agreed on four processor histories.
The same revision passed offline report verification with SHA-256
`404417942ddbfd3c85e1ded557bb9aa5cc372f4940114c77ef6acded6f7984d8`.
The local report belongs to this revision. The run leaves production
issuance policy, broader processor and compiler proofs, privacy review
and independent reproduction open.

### Save and review a public mint report

With the same environment and a clean checkout, run the following command
in place of the full check above. Choose a new output directory.

```bash
python3 -B scripts/proofs/report-confidential-token-mint.py --full build/experiments/mint-assurance
```

Keep the printed JSON digest in a separate trusted record. To check both
files offline on the same clean revision, set `trusted_sha256` from this
record and run

```bash
python3 -B scripts/proofs/report-confidential-token-mint.py --verify-sha256 "$trusted_sha256" build/experiments/mint-assurance
```

Review validates the recorded evidence and regenerates the Markdown without
starting a node. The digest binds the files to the trusted record. Independent
reproduction requires a fresh full run. The report lists open release
requirements even after a successful local replay.

## Two-call mint

The same replay includes [TokenMinter.claimMint](../../examples/openzeppelin/ConfidentialTokenComposition.lean). The ordinary reference evaluator refuses cross-contract claims. The [caller proof](../../proofs/ConfidentialTokenMintCaller.lean) establishes this rejection and evaluates the actual circuit, route read, claim operands, counter update and returns around an explicit claim check. A valid request binds the opening, high byte, low 31 bytes and amount in order. An overflowing counter prevents success.

The [pair](../../proofs/ConfidentialTokenMintPair.lean) evaluates the caller and checks its target, selector and commitment against the callee before running mint. It compares both owners’ private inputs directly in the model. Public commitment equality alone would need a separate cryptographic assumption. The [review check](../../proofs/ConfidentialTokenMintAdmission.lean) compares the observed order, addresses, operation names, profiles, verifier digests and intent identifier with independently supplied expectations.

[Joint credit](../../proofs/ConfidentialTokenMintJointCredit.lean) links one increment to a committed pair and proves the supply and recipient credit increase by the caller’s amount under the mint premises. The same callee run yields the decoded ledger projection. [Examples](../../proofs/ConfidentialTokenMintPairExamples.lean) advance the counter from 7 to 8 and reach the supply cap. They reject altered amounts and recipients even under collisions in the toy hash, a changed route, reversed calls, replay, overflow and substituted review data.

### Independent operation guarantees

[Certified pairs](../../proofs/ConfidentialTokenMintCertifiedPair.lean) require
one successful-call refinement per reviewed endpoint and artifact authority.
The caller supplies one counter increment. The callee supplies both the supply
increase and recipient credit under the mint premises. An interpreter omitting
any of these effects fails the corresponding fixture obligation. A refinement
alone gives no progress guarantee. The positive example checks a payable pair.

[Identity controls](../../proofs/ConfidentialTokenMintCertifiedPairIdentityControls.lean)
keep the request and claim fixed. The fixture dispatcher rejects changed
callee bytes after staging the caller. Reviewed admission rejects a substituted
verifier key. These checks rely on the fixture dispatcher and authenticated
host inputs. They establish no connection to a live deployed verifier.

[Witness controls](../../proofs/ConfidentialTokenMintCertifiedPairWitnessControls.lean)
use the same caller claim with two private mint seeds. Both settle with
different encrypted outputs. A zero scalar refuses after caller staging
and preserves both ledgers and the intent list. The coordinator checks
shared private arguments separately. This example establishes no privacy
guarantee for witness exchange.

The [reviewed commit](../../proofs/ConfidentialTokenMintDeploymentBoundary.lean)
checks both presented authorities against the supplied installed identities.
The replay compiles both contracts afresh, reproduces the selected caller
lowering and checks the mint layout. [Seven controls](../../scripts/proofs/MintReviewBytes.lean)
change source or build identity, either installed authority, caller bytes, operation
role or target. The fixture supplies the authority records. Authenticating
those records and relating the interpreters to native execution remain
external obligations.

The [candidate report](mint-certified-evidence.json) records the exact
propositions and axiom sets for source correspondence, joint credit and
reviewed credit. The replay exports their full dependency closure and
checks the pinned bytes in a fresh Lean kernel. Four tests change the
selected roles, declarations, field premise or axiom list before export.

The same command compares the fresh caller and mint Impact plans, ZKIR
relations and target with the [pinned funded report](funded-mint-receipts.json).
The historical compiler revisions identify the recorded builds. Matching
bytes do not authenticate the present compiler or its inputs. The
[manual workflow](../../.github/workflows/foundation-source-evidence.yml)
runs these checks without a wallet or ledger.

Run `bash scripts/proofs/replay-mint-pair-history.sh --with-native` to
exercise the [native seed exchange](../../scripts/proofs/native/mint_seed_owners.rs)
against both freshly emitted operations. A separate mint process prepares
two public offers using different private seeds. The coordinator reuses
one caller offer, entering snapshot, binding and expiry. Both drafts have
the same caller statement and credit 12 at epoch 1. The pending balances
and memos decrypt to 12, with different ephemeral points. Replaying the
second mint from the first mint’s successor fails with `ReadMismatch`.
These are two
alternative drafts. No transaction is submitted.

### Serial mint histories

Run `bash scripts/proofs/replay-mint-pair-history.sh` to rebuild the proofs and check the axioms of the certified pair and 12 history results. This replay uses no wallet or network settlement.

The [history proof](../../proofs/ConfidentialTokenMintPairHistory.lean) follows a finite list of attempts on one deployment. Each accepted identifier appears once. A later attempt with the same identifier fails even after intervening calls or changes to the arguments. Refusals leave both states unchanged. The accepted count fits UInt64 and the resulting supply fits UInt128. The examples exercise reordered calls, repeated recipients, duplicate IDs and retries at the limit.

The [totals proof](../../proofs/ConfidentialTokenMintPairTotals.lean) counts each submitted recipient once, including recipients with only failed attempts. Their accepted amounts sum to the public supply increase. To interpret an individual total as [encrypted pending credit](../../proofs/ConfidentialTokenMintPairCredits.lean), supply the matching initial key and opening, an amount within the proved bound and the Jubjub model, including its short-period exclusion.

These results assume authenticated host inputs, reviewed identifiers, serial atomic decisions and no intervening writes outside the history. They do not establish native settlement or concurrent execution.

The [atomic transition](../../Noctium/Verification/AtomicPair.lean) models one isolated snapshot, a fresh identifier and a final decision. It assumes authentic host data and atomic settlement. It does not prove ledger concurrency rules, caller compiler preservation, signature verification or deployed identities. [Linked native proofs](confidential-token.md#offline-proofs-for-one-linked-intent) check a separate offline example.

## Information released by the guards

[The mint observer](../../proofs/ConfidentialTokenMintRelease.lean) selects
groups 28 through 45, counting from zero. For successful calls with matching
ledger reads, two observations agree exactly when the recipient, prior memo
presence and prior epoch presence agree. A decoder recovers all three.
Independent initializers use zero padding when inactive. The proof checks
the source membership reads and rejects a crossed guard and a changed
recipient. Other groups and failures fall outside this observer. The public
supply difference separately reveals the minted amount.

[The failure-aware source observer](../../proofs/ConfidentialTokenMintFailureRelease.lean)
uses the actual mint entrypoint result. It releases the success bit and, only
on success, the recipient and prior memo and epoch presence from the source
membership reads. Under a valid recipient and the stated history shape, two
runs with the same decision and authorized release have the same view. At
supply `UInt128.max - 1`, changing only the private value from 1 to 2 flips
the decision. Stale-epoch and wrong-pending guard failures both hide the
recipient and presence in this view. Other public input fields, full ledger
state, failure text, fees, timing and host traffic remain outside its scope.

The [source error proofs](../../proofs/ConfidentialTokenMintRunFailure.lean)
show how a successful circuit followed by a failing guard or effect returns
the exact error through `mintEntry.run`. The evaluator returns no successor
state. The maximum-supply example reaches the guard successfully, then
rejects a one-unit increase. Run `scripts/proofs/replay-mint-native-release.sh`
to rebuild these proofs and scan their axioms. Ledger rollback lies outside
this result.

The [host-control replay](../../runtime/src/witness_execution.rs) uses the
[complete authenticated 16-operation bundle set](mint-full-bundles.md) and
official SRS. After preparing registration and a mint to `UInt128.max - 1`,
it tests the next call against a synthetic admitted state token. Value 2
and a stale epoch complete source control, then native preparation rejects
both as `InvalidPrivateInput`. A changed pending read fails source control
with `execution_rejected` and no authored message, then preparation rejects
as `InvalidSource`. Cancellation returns identical state data after each
refusal, and a corrected value-1 call completes and prepares. No proof,
journal commit, ledger submission or finality occurs in this replay. It
records the actual host failure phases and token rollback, not a full
privacy statement for other observers.

On 2026-12-14, a clean checkout of `ee3c6c07` with ConfidentialToken source
SHA-256 `0cae34e3734b76bcd3caa8f84ca18b0ad4bc1462f0ace1b1fa938af23dd53d95`
authenticated all 16 operation bundles and replayed the funded localnet
observer with a temporary vendor-link launcher. Four finalized receipts
covered three operations. The composed-call receipt passed nine mutation
rejection checks across eight classes. The focused host rollback test
passed with overflow, stale epoch, invalid pending state and corrected retry.
The public observer report has SHA-256
`ba782a5028417565830cdddbab5236ec1e54f35efa583abf25f9e6a738c419c5`.
The sanitized local evidence summary is
`build/experiments/98-exact-head/evidence-summary.json`, SHA-256
`52ba556d6fe5cc59792eb617c005d9ddb843c810c1239893ce54105596ac72f5`.
Generated bundles and isolated caches were removed after the replay. The
assurance launcher now links the vendored Rust sources into its temporary
checkout (`295f1e70`). The processor proof dependency and full release
qualification remain open.

For the host-state failure test, use the [complete bundle replay](mint-full-bundles.md)
from the repository root. The command checks both Rust tests by name and
removes its generated bundles on exit. A run with cached official parameters
needs no network access.

```sh
python3 -B scripts/proofs/replay-confidential-token-full-bundles.py --check-mint-failure
```

[The composed observer](../../proofs/ConfidentialTokenMintPairRelease.lean)
sees the commit decision and, on success, the reviewed destination, selector
and commitment. The decision itself reveals information. Two requests with
the same toy commitment lead to different decisions. A separate hypothetical
preview evaluates the caller prefix even for attempts rejected before
submission. Publishing this preview on failure would reveal an unreviewed
route. Neither policy establishes cryptographic hiding or covers timing,
fees, logs, private journals or the full public ledger.

[The checked claim projection](../../proofs/ConfidentialTokenMintNativeObservers.lean)
takes the claim from the replayed caller groups and the digest from the
checked mint header. With a linked pair and a modeled commit, the public
event carries the reviewed token address, mint selector and mint commitment.
A failed link or refused settlement publishes only the refusal bit in this
projection. The link checks the parent edge and compares the four ordered
private operands within the joint replay. The model relies on host
authentication of the ordered offers, their identities, the entering states
and the final decision. Full statements, ledger values and peer previews
fall outside this event.

## Stateful public replay

Run `python3 -B scripts/proofs/check-mint-sequence.py` with cached Rust
dependencies. The [review fixture](../../tests/fixtures/mint-sequence.json)
starts after registration with zero supply and no memo or epoch entry.
[Lean](../../scripts/proofs/MintSequence.lean) runs the actual entrypoints
with deterministic test oracles. [Rust](../../runtime/tests/confidential_token.rs)
uses the emitted artifacts, native checker and its own registered account.
Each implementation reads the last accepted ciphertext from its own state.

The public sequence accepts 10, rejects a repeated epoch, accepts 7,
rejects an overflowing sum, then accepts 1. Supply ends at 18 with epoch 3
and three memos. Only the requested amount, epoch, decision and resulting
counters are compared. This synthetic fixture intentionally publishes the
requested amounts. It excludes keys, seeds, ciphertexts and failure details.

The report distinguishes a changed policy digest, malformed trace, wrong
input order and a differing public observation. Reusing a stale epoch first
diverges at step 2. Advancing the epoch on overflow first diverges at step 4.
The reduced traces replay the separate arithmetic policies. Both actual
implementations execute all five calls. The comparison covers neither
finality nor equivalence of the cryptographic oracles.
