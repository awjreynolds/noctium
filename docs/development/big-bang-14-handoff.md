# Big Bang 14 assurance, Android and browser maintenance

Building on [Big Bang 13](big-bang-13-handoff.md), this batch extends the Lean
proofs from source to shipped bytes and token calls. It also qualifies the
Android host again, lets a browser worker propose maintenance, and prepares
the material an outside reviewer needs.

## Not done

- Browser maintenance has not run in Chrome when this text was written. The
  Linux SDK qualification contains the live step, and the pull request records
  its result.
- Both browser recovery cases start from `Submitted`. No browser run recovers
  from `AwaitingCas`, which the Node lock run covers.
- No comparison of macOS and hosted Linux builds of `ScalarWitness` has run.
- `registerWithKey`, `sweep` and `transferFrom` have no native equivalence
  proof.
- The shipped-build theorem does not cover events, bytes, sets, nested maps,
  member reads or Merkle trees.
- All 24 strict SDK findings remain open. No localnet record closes one.
- The 220-row native matrix has stale input digests. It needs a replay after
  this batch merges.
- The policy records for claim and mint are unapproved candidates.
- No outside review has taken place.

## What changed

| Area | Result | Details |
| --- | --- | --- |
| Shipped builds | Source and shipped bytes agree in both directions for scalar cells and plain maps, including returned values and guards. | [Assurance](assurance.md) |
| Token calls | `burnFrom`, `approve` and `transfer` accept exactly the successful source calls, under the premises stated in the guide. | [Confidential token](confidential-token.md) |
| Compiler rewrites | Shared cached rows and Jubjub coordinate reuse are exact for accepted lowerings with the default passes off. Packing and byte-leaf reuse are proved for each lowering step only. | [Rewrite readiness](zkir-optimization-readiness.md) |
| Compositions | A checked inventory lists 614 admitted and 153 refused type combinations. | [Compositions](../compatibility/compositions.md) |
| Android | The emulator qualification and the paired page-refusal checks ran again on current code. | [Qualification](android-1598-qualification.md) |
| Builders | A tool compares the `ScalarWitness` outputs of two builders file by file, and the Linux qualification records its side. | [Scalar builders](sdk-scalar-builders.md) |
| Browser | A browser worker opens a staged contract, proposes maintenance and recovers it. | [Upgrade guide](staged-verifier-upgrade.md) |
| Guide and review | Contract authors have a guide with compiled examples. Outside reviewers have a scope, runbook and evidence index. | [Guide](../guide/README.md), [review pack](../review/README.md) |

Term comparison now stops at the first difference. Compiling
`tests/SignaturePayloads.lean` fell from 62 to 6 seconds on the development
Mac, with the same emitted bytes.

Five theorems were false as stated because no check compiled their files:

- In `ConfidentialTokenMemoVerification.lean`, two theorems ran effects with the
  caller's paged bindings. `Entrypoint.run` uses the entrypoint's own, and the
  premise now says so.
- In `IndependentCalleeAdvance.lean`, three theorems now require a context
  without paged bindings.

`scripts/check-unrun-lean.py` compiles every test and proof file that no other
script or workflow names. Some files are named only by scripts that no workflow
runs, so CI still does not compile those.

## Checks added to hosted workflows

The pull-request check covers the diff and retained records. It now includes the
Android preflight refusals and the pinned SDK gate records. Someone must start
the workflows below by hand.

| Workflow | Added checks |
| --- | --- |
| Compiler and contract examples | A second job with the theorem corpus, policy edits, saved token circuits, compositions, guarded trace proof, shipped replay, rewrite proofs and unreferenced Lean files |
| Foundation source evidence | Token call equivalences, in their own job |
| Native proof smoke | Runtime library tests, saved token circuits and Jubjub coordinate admission |
| Linux SDK qualification | Browser maintenance in Chrome |

## Mutation testing

Each change was tested with plausible bugs, one at a time, and restored
afterwards. All bugs left in the code are now caught. Counts are given where a
complete tally was kept.

| Area | Bugs tried | First missed, now caught |
| --- | --- | --- |
| SDK gate records and coverage | 44 | None |
| Scalar builder comparison | 21 | Swapped prover and verifier key paths |
| Android page refusals, on the emulator | 24 | None |
| Contract author guide | 11 | None |
| Jubjub coordinate admission | 8 | None |
| Composition inventory and native matrix | 17 | A type lost when a combination varies two types |
| Shipped-build returns and guards | 15 | None |
| Browser maintenance | 39 | Two staged-descriptor bugs hidden by an unrelated K7 failure, and three others |
| Token `burnFrom` | 13 | A hard-coded escrow flag, now caught by changing each compared wire in turn |
| Token `approve` and `transfer` | Not tallied | A host condition that was always true |
| Term comparison | 7 | None |
| Unreferenced Lean file check | 18 | Warning text could satisfy an expected error |
| Theorem corpus, policy records and value reuse | Not tallied | None recorded |

The reuse run was repeated one bug at a time after overlapping batches spoiled
four results. The signature checks shared with Node were not mutated again for
the browser, because that Rust code did not change.
