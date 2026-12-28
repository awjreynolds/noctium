# Accept a tally only with a count proof

Decision proposed for after launch. Start with one unconditional batch and qualify
one proof first. Hold larger batches until the real count key fits the proving
budget. Keep C-STDLIB-PROOFVERIFICATION at “later” pending evidence. The
[existing experiment](inner-proofs.md) has a Lean test and a separate Rust API.
The compiler does not accept this proposed entry body today.

## One source form

```lean
entry finalize uses tallyInputs where
  read closed as isClosed
  assert eq(isClosed, true), "poll still open"
  read electionDomain as expectedDomain
  read closedRoot as expectedRoot
  assert eq(expectedDomain, domain), "wrong election"
  assert eq(expectedRoot, root), "wrong ballot set"
  assert missing(results[domain]), "already counted"
  verifyProofs Count [
    countProof(domain := domain, root := root, tally := tally)
  ]
  insert results[domain] := tally
end
```

The build supplies the reviewed constant `Count`. The circuit `tallyInputs`
declares public Native inputs `domain`, `root`, `tally`. The operation declares
`countProof` as a private proof slot. The prover fills slots in list order.
There is no proof-valued expression, return value, boolean, user accumulator,
constructor, branch, loop, helper or second batch. Additional requests use the
same syntax and key. Fix the length at compile time, initially one, at most four
after qualification. A batch means all statements hold.

Initialize a unique domain per deployment, network, action and election.
Freeze the canonical root only at poll closure and require closed status before
finalization. The root must commit to the
entire ordered ballot set including its size. Review the count relation for
domain binding, eligible ballots, duplicate policy, inclusion of every ballot,
integer bounds and exact sum without field wraparound. The outer write uses the
same tally wire. A valid proof of a free scalar gives no counting guarantee.

For shards, bind each slot to its expected distinct shard domain and closed root,
require exhaustive disjoint coverage, and constrain the bounded sum before writing.
Four valid proofs alone establish neither coverage nor a total. A fresh proof of
an old statement still describes the old election. Consume the result slot
atomically and test competing submissions. Treat the public accumulator as
potentially linkable across repeated uses.

## What reaches the verifier

Use the versions in [Cargo.lock](../../runtime/Cargo.lock). Paths below refer to
ZKIR 4.0.0-rc.2 at `57039d9` and Ledger 10.1.0.0-rc.2 at `e95ea68`.

1. Lean checks visibility, disclosure and schema before erasing types. Derive
   each operand from the same public input used in the state checks or write.
   Preserve ordinary lowering. Immediately before terminal output, emit
   `inner_proof` then `prepare_verification` per slot, both guarded by literal
   one. Preparation fixes the key and uses the ordered Native instance, with
   no committed instance. For multiple slots emit one ordered `accumulate`.
   End with one `verify_accumulator` on the sole result. This exposes a
   deferred pairing obligation as public inputs. No pairing runs in the circuit.
2. ZKIR `zkir/src/ir_instructions/prepare_verification.rs` assigns the fixed
   key and bases, reads a Poseidon transcript and collapses a verifier
   accumulator. See also `accumulate.rs`, `ir_vm.rs` and `ir.rs::prove`.
   The outer proof uses Blake2b. ZKIR separates the accumulator prefix from
   the ordinary statement and transports the prefix on the proof.
3. With proof verification compiled in, enabled and in real mode,
   `ledger/src/verify.rs` resolves the installed operation by address and
   entry and builds the statement from the binding input, communication
   commitment and guaranteed then fallible transcript programs.
   `ledger/src/structure.rs::proof_verify` selects the V4 key.
   `transient-crypto/src/proofs.rs::VerifierKey::verify` requires the key's
   accumulator count (one here), prepends its field encoding, verifies the
   outer proof and checks each deferred pairing. Require success through
   state application as well as proof acceptance.

Under proof soundness and the reviewed installed circuit, acceptance establishes
existence of a valid proof per bound statement. The ledger never receives slot
names, the inner proof files or their provenance. A host's successful
`verify_offcircuit`, WASM `verifyProof`, ZKIR `check` (preprocessing), fresh
key generation or local verification supplies no evidence of installation,
state acceptance, a particular prover, distinct proof bytes or freshness.
The [Rust path](../../runtime/src/inner_proofs.rs) preflights each pairing,
constructs Direct witnesses, checks the expected outer statement and verifies
locally against a freshly generated key. Keep these early failures.

Upstream supplies the gadgets and an off-circuit verifier. Its normal
`IrSource::prove` has no Poseidon output switch. See `zkir/src/testing.rs`
for the separate echo producer. An ordinary contract proof is unsuitable.
Require an independently reviewed Poseidon count producer using the pinned
stdlib and matching setup. Upstream supplies no vote relation, field names,
replay policy or trusted mapping from a bare key to election semantics.
This subset does not expose the full Compact accumulator API.

## Key identity and rotation

Ship one reviewed, content-addressed package with the contract source. Pin
the manifest SHA-256 in a tracked Lean build input. Include the bare
`MidnightVK<KZG>` in Processed format, its length and lowercase SHA-256,
ordered field names and Native types, zero carried accumulators, transcript,
setup identity, relation source and build digests, tool versions and keygen
recipe. Hash exact manifest bytes, reject duplicate keys and unknown fields,
bound sizes before allocation and verify the blob before decoding. Reproduce
the key from the reviewed relation. Never trust a caller, URL, file name or
candidate IR to supply the expected digest or schema.

Embed the bytes once in `inner_vks` as a byte array. Each `vk_hash` is
`0x` plus SHA-256 of the bare bytes. A ledger VerifierKey includes an
accumulator count prefix and is a different format. Lean's header check
only screens architecture and arity. Require native full decoding, EOF,
canonical reserialization and matching arity. Bare bytes alone cannot
identify field meanings, carry convention or the reviewed relation.

Bind the manifest, slot order, operand mapping, ordinary program, emitted IR,
parameter digests and outer key hashes into the release record. Compare the
generated outer VK with the independently approved deployment key. Check
the installed operation before proving. Replace a key by reviewing a new
pin, regenerating IR and outer keys, invalidating cached bundles and proofs,
and authorizing an operation upgrade or new deployment. Retest both directions
across the change. Old installations retain their old policy. A schema-only
edit also requires review and rebuild even if the key bytes stay equal.
Changing labels alone gives no cryptographic separation. Bind a new domain
when previous statements must expire.

## Refusal tests for implementation

Use [Lean](../../tests/InnerProofs.lean) and [native](../../runtime/tests/inner_proofs.rs)
as starting points. The following are release requirements, including checks
beyond those experiments.

| Fault | Earliest refusal and independent evidence |
| --- | --- |
| Empty, oversized or conditional batch, missing slot, duplicate name, namespace collision, reused proof handle | Reject in typed IR. Allocate fresh internal identifiers and compare exact emitted rows. Reject extra, missing, prefilled or out-of-order host slots. |
| Wrong, absent, extra, duplicate, unused, tagged, malformed or trailing key, substituted manifest and key together | Enforce the independent build pin, one canonical decoded key, exact digest references and trusted base. Reproduce the key. Exercise a different valid same-arity key. |
| Wrong carry count, recursive child, extra encoded tail or wrong transcript | Require reviewed zero-carry provenance, exact arity, no carried witness and Poseidon verification. Keep Rust carry experiments outside this path. |
| Missing, extra, repeated or reversed labels, private, conditional, unknown or non-Native input, alias, stale offset | Match one to three distinct ordered fields, resolve unique public wires before erasure, reject duplicate operands within a statement. Derive offsets by encoded width. Test mixed widths and transcript reads. |
| Correct labels but exchanged values, changed schema on both sides, unrelated write | Pin the producer schema and review the source mapping against state. Compare ordered identifiers and disclosure metadata. Test asymmetric known answers and mutate the write independently. Equal values cannot demonstrate order. |
| Bad, truncated, foreign, swapped or stale proof | Bound and frame the private input using the producer format. Verify against exact key and instance before proving. Test a valid proof for another tally and demand real outer verification even if preflight is skipped. |
| Copied bytes in two slots, rerandomized proof, repeated statement or replay | Refuse duplicate blobs at ingress and duplicate static tuples in Lean. Enforce distinct expected domains in circuit and spent state on ledger. Names and byte deduplication alone give no uniqueness guarantee. |
| False or mismatched guard, skipped preparation, reused or dropped accumulator, alternate selection, reordered join, omitted or extra exposure | Reconstruct the complete program from independent inputs and require equality. ZKIR checks matching guards and linear use but supports guarded skips and accumulator selection. Keep ordinary loader refusal. |
| Wrong outer key, statement, count, changed accumulator or failed pairing | Pin installed V4 key and one exposure. Check full statement and native verifier. Test count and prefix edits separately from a well-formed outer proof carrying a failing pairing. Require ledger refusal and unchanged state. |

## Delivery gates

Estimates are engineering days including focused tests, excluding review,
parameter acquisition and ledger scheduling. E means the compiler emission
digest for an affected contract. P means the compiler proof digest, distinct
from a proof file hash. See [compiler identity](../../scripts/compiler_identity.py).

| Stage | Size | Digest impact | Evidence before proceeding |
| --- | --- | --- | --- |
| Produce the actual count relation and package outside the compiler | Large, 5–10 days for a bounded ballot format | Neither E nor P. New relation, setup, PK, VK and manifest hashes | Rebuild independently. Verify real Poseidon proofs with asymmetric values. Refuse an omitted ballot, duplicate vote, wrong election, wrong root and off-by-one tally. Size the real wrapper again. |
| Add one checked effect in Frontend/Core, IR, disclosure and Backend/Zkir | Medium, 3–5 days | E and P. Include the generated Lean pin in the emission dependency closure | SEM. Move the standalone test into the compiler path. Compare exact rows, identifiers, witness order and disclosures. Mutate each refusal above. Check an ordinary entry still refuses proof rows. |
| Connect package admission, private witness delivery and outer proving in Rust | Medium, 3–5 days | Neither compiler digest for Rust alone. Refresh runtime, program, key and bundle hashes | ZK. Run real_inner_proof, exact_admission_and_preflight and ordered_batch_with_public_transcript, then prove the compiled vote entry with the reviewed key. Check one accumulator, tampered proof and wrong statement. |
| Install and exercise one entry under full verification in a future authorized run | Medium, 2–4 days | New evidence and deployment identity. Recompute E for a changed example and P for compiler edits | LEDGER. Record installed VK, address, transaction, closed root, accepted tally and final state. Check rejection with unchanged state for early, replayed, stale, changed and wrong-key submissions. |
| Raise the bound only after a four-shard test | Medium, 2–4 days plus proving | E and P for a compiler limit change. Regenerate outer keys and evidence | Repeat SEM, ZK and LEDGER. Record rows, chosen k, parameter hashes, peak memory, proof size and latency. Check missing, repeated and transposed shards. |

This design alone changes neither digest. In a later rotation a generated Lean
pin in a separately imported module outside the compiler tree changes the
affected contract's E, with P stable. The entry file itself is excluded from
E, so pin its source hash separately.
A raw sidecar swap must fail before compilation. A compiler digest alone never
authenticates the installed key. Keep the refresh's evidence separate.

## Local sizing trial

Measured with the pinned Rust dependencies on the Night 172 base. These
are real Poseidon proofs of public field values. Neither leaf counts votes.
The wrapper contains one unconditional Impact over every argument, no
communication commitment, the verification sequence above and empty output.
The base column omits the verification sequence and key. All rows describe
outer circuits. They exclude lookup table rows and do not measure fees.

| Native fields per proof | Proofs | Base rows | Wrapper rows | Chosen k | JSON bytes |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 1 | 1 | 3 | 98,985 | 17 | 3,701 |
| 1 | 4 | 6 | 424,077 | 19 | 4,648 |
| 3 | 1 | 5 | 99,021 | 17 | 3,835 |
| 3 | 4 | 14 | 424,221 | 19 | 5,220 |

To repeat, use the scalar test's `Scalar::Leaf` and a second relation with
the default chip architecture. For the second, assign each of three fields
and constrain each as a public input in order. Use verified k=9 parameters,
`setup_vk`, `setup_pk` and `prove` with PoseidonState and OsRng. Take consecutive
values from 123, split into disjoint tuples of the indicated width. Generate
four independent proofs per width and reuse the first for the single case.
Both leaf keys were 1,228 bytes. Each proof was 2,580 bytes. Bare VK SHA-256
in width order:

```text
eff57b4a1b96057318b457d5cd4af9c58c797c802736a55eb990914955b8f334
eb88cc331bc30ed924c1a498018c398ab7acf411f38d35b448bfbd7f291f4d21
```

Use the [native test](../../runtime/tests/inner_proofs.rs) base with arguments
`%input_x0` onward, binding input 99 and matching public transcript inputs.
Use `%p_i`, `%a_i` and joined `%a` as in the Lean test. Measure compact
serde_json bytes with the key embedded. Load against the independent base,
prepare Direct witnesses with carry disabled, require one exposure and read
`IrSource::model().rows()` and `InnerCircuit::k()`. Recheck with the stdlib
cost model at the selected k. Both row counts agreed in every case.

The preflight refused a repeated first proof for a distinct fourth statement
and exchanged first and second values in a three-field instance. Exact
admission refused a reversed accumulator list. Restored cases passed.
The separate admission test refused a substituted key and a genuine proof
for another value. The trial generated no outer proofs. The local verified
parameter cache reached k=18. Four leaves require k=19 here, below the
[runtime ceiling](../../runtime/src/circuit_keys.rs) of 25. Budget from the
actual count key and full entry before making a deployment decision.
