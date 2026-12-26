# Noctium roadmap

A run on this page that names no ledger used Ledger 9 and has not been repeated on Ledger 10. The one exception is the trial of the [layout migration](development/layout-migration.md), which used Ledger 10.

## Merged on 20 December 2026

[Big Bang 11](development/big-bang-11-handoff.md) brought transaction recovery and typed results to the SDK. Local checks compared 589,824 readback cases across six operations. Three Node recovery runs covered nine finalized transactions, including reply loss after commit. They used an [older build](development/typescript-sdk-replay.md#runs-not-repeated-on-the-current-build) on Ledger 9 and are not evidence for the current one. Their record is deleted. In `fcbbb832`, the K8 caller and K7 claim settled in one funded Ledger 9 transaction. The [mutation log](development/big-bang-11-mutations.md) lists the defects each test caught.

[Big Bang 12](development/big-bang-12-handoff.md) added recovery for verifier replacement and locking. In the [installed SDK run](development/sdk-staged-upgrade-installed.json), each update was submitted once. New Node workers verified finality after the reply was lost and preserved the committed state across another restart. The run used Ledger 10.

Both merges passed [Linux SDK qualification](development/typescript-sdk-replay.md#linux-qualification-results) under the development policy. The Linux transactions covered `ScalarWitness.claim` only. The 24 strict release checks remain open. The [15 December status](development/roadmap-local-qualification-2026-12-15.md) records earlier experiments and limits.

## Proof goals

We chose Lean so an author could state a financial rule beside a contract, prove the rule over the code people run, and give an auditor a way to check the link to Midnight. Start with one question. If a mint succeeds, did the recipient receive exactly the amount added to public supply?

**A successful source mint credits the recipient by the increase in public supply.** The [circuit equivalence proof](../proofs/ConfidentialTokenMintCompleteness.lean) constructs a native witness for every admitted source mint. The [ledger proof](../proofs/ConfidentialTokenMintPreservation.lean) links the same assignment to all fifteen reads and the encoded successor. An [offline proof](development/mint-proof.md#offline-verification) verifies one native mint. A synthetic funded localnet run finalized the composed mint and checked both exact post-states. Independent deployment certification remains open. [Replay the mint proof](development/mint-proof.md) · [Release criteria](compatibility/GOAL.md#delivery-goals-and-exit-gates) · [Live work and ownership](https://github.com/awjreynolds/noctium/issues/1)

## Where the evidence stops

- For decoded mint programs, Lean now proves [agreement between the tagged memory model and the checked processor](development/mint-proof.md#one-accepted-processor-run) under explicit curve and hash assumptions. A successful modeled run gives the recipient credit and supply result under the account and caller premises. The [coordinate admission controls](development/mint-proof.md#coordinate-admission) compare 14 coordinate pairs with the Lean predicate. On ZKIR 4.0.0-rc.2, both accept the three valid points and refuse the 11 wrong pairs. General correspondence with the Rust VM remains open.

- The [220 native capability rows](compatibility/native-220.md) each describe one observed behaviour. Not every row has current evidence: [the page](compatibility/native-220.md#replay-the-rows) gives the counts. Counting rows tells us nothing about how many operations have a preservation theorem. The [capability inventory](compatibility/compact-feature-matrix.json) has 265 rows, one of them for a Noctium extension. The 220 native rows are judged against Noctium's own criteria. Equivalence to Compact is a separate question, and the inventory marks it as unverified in all 265 rows.
- For [GuardedWitness.claim](../proofs/GuardedWitnessOperation.lean), Lean proves agreement in both directions between source execution and the matched native circuit and ledger plan. The theorem covers arbitrary private field lists and any prior value in the single ledger cell. [Eight offline proofs](development/guarded-witnesses.md#native-proofs-for-both-branches) include zero and the largest field value. A [funded local replay](development/guarded-witnesses.md#funded-guarded-calls) finalized both branches on one deployment and reopened the private journal after each commit. The host sees which providers run. Storage and chain finality remain outside the Lean theorem.
- [BoundedScalars.apply](../proofs/BoundedScalarsOperation.lean) has source completeness and soundness for arbitrary satisfying assignments under explicit assumptions, including initial state and byte identity. Lean also [reconstructs the unique request and prior value](../proofs/BoundedScalarsReconstruction.lean) from satisfying field streams. The decoder checks each bound before evaluating the sum. The [observed history proof](../proofs/BoundedScalarsObservedHistory.lean) links modeled steps to source decisions. After a positive write, all later in-range calls fail and preserve the total. Its [offline proof](development/bounded-scalars-proof-binding.md) accepts 510 and rejects 509. The [macOS and Linux cold builds](development/bounded-scalars-cold-proof-replay.md) ran on one physical host. All 15 fields matched, including the verifier key and ordered public statement. [Finalized operation identity](https://github.com/awjreynolds/noctium/issues/101) stays open.
- The [PrivateClaim ledger review](development/private-claim-ledger-review.md) ties the source proofs to the ledger-only manifest, Impact plan and circuit bytes at `9d12ae53`. The standalone relation comes from a separate emission. A [separate Ledger 10 audit](development/private-claim-deployment-audit.md#ledger-10-development-replay-26-december-2026) checked deployment at block 25 and the claim at 28, then verified both again after restoring the chain. Business approval stays open.
- For [ConfidentialToken.mint](../examples/openzeppelin/ConfidentialToken.lean), [mint_recipient_credit](../proofs/ConfidentialTokenMintOperation.lean) links the encrypted pending amount and supply under the stated balance, key and group assumptions. The [native soundness proof](../proofs/ConfidentialTokenMintSoundness.lean) derives the source call from arbitrary satisfying assignments and matching account reads. [Kernel replay](../proofs/ConfidentialTokenMintReplayWitness.lean) checks complete native assignments and projected ledger transitions for four concrete histories. [Native examples](development/confidential-token.md) exercise the wider transaction.

- The [two-call projection](development/mint-proof.md#two-call-mint) links one caller increment with the mint credit and supply delta. [Offline native verification](development/confidential-token.md#offline-proofs-for-one-linked-intent) checks both attached proofs on one unfunded intent. The [reviewed settlement proof](../proofs/ConfidentialTokenReviewedSettlement.lean) characterizes when both states change under the host assumptions. A funded Ledger 10 localnet replay matched both finalized states and verified the installed keys in submitted call order. The [26 December comparison](development/confidential-token.md#retained-mint-replays-from-26-december-2026) links the public DUST observation to the receipt and checks separate processor and funded runs on one revision. Independent certification of the deployed operations remains open.
- The [eligibility registry and escrow pilot](development/eligibility-escrow.md#two-contract-composition) checks two source operations, a linked native proof pair and a separate-owner funded localnet intent. The [registry proof](development/eligibility-escrow.md#registry-preservation) connects source authorization to the selected circuit and ledger operations in both directions. The [pair proof](development/eligibility-escrow.md#joined-authorization-and-payout) relates both native witnesses to a funded source commit under explicit hash and host assumptions. The [history proof](../proofs/EligibilityEscrowHistory.lean) shows a funded vault pays its registered beneficiary in full at most once. Both owners reproduced the finalized states and rejected stale reads. The [funded audit](development/eligibility-escrow-funded-audit.md) reverified both included proofs with the installed keys. Lean matched all 127 statement fields at the deployed addresses. Independent builders, author sessions and release review remain open.

The [escrow observer proof](development/eligibility-escrow.md#two-contract-composition) characterizes when two histories from the same funded state agree on all 127 committed proof fields and both final ledgers. Equal balances alone do not imply equal statements.

The [direct burn checker](../proofs/ConfidentialTokenBurnProgram.lean) compares all 516 typed rows. Given a satisfying assignment and the Jubjub model, the [debit proof](../proofs/ConfidentialTokenBurnChecked.lean) links the caller hash, spendable balance and supply decrease to all 34 modeled Impact groups. For a successful source burn with canonical output coordinates, the [successor proof](../proofs/ConfidentialTokenBurnSuccessor.lean) matches all 12 encoded ledger slots. The [history proof](../proofs/ConfidentialTokenBurnHistory.lean) adds accepted debits across calls and excludes immediate reuse of a positive burn witness. The [native replay](development/confidential-token.md#transfer-and-direct-burn) compares 15 public and 98 private inputs. The [witness constructor](../proofs/ConfidentialTokenBurnPrepare.lean) fills all 516 rows from a supplied record and checked oracle answers. The [ledger constructor](../proofs/ConfidentialTokenBurnLedgerWitness.lean) reads the source snapshot and runs the checked plan with the same assignment. The [source proof](../proofs/ConfidentialTokenBurnSourceComplete.lean) derives preparation and the exact ciphertext written from a successful burn, given checked artifacts, an encodable snapshot, the pinned modulus and coordinate preservation. The [source history proof](../proofs/ConfidentialTokenBurnSourceHistory.lean) constructs ordered witnesses, reconciles every debit with final supply and excludes reuse of positive witnesses after further burns. Four native calls check the ten Rust operands, including two successive debits with a shared oracle table and 20 ordered reads. The [reverse proof](../proofs/ConfidentialTokenBurnReconstruct.lean) recovers funded ledger preparation, both tapes and the exact final machine from any satisfying assignment and accepted plan. The [source equivalence](../proofs/ConfidentialTokenBurnSoundness.lean) proves the actual source call succeeds on the recovered inputs and matches the encoded successor. The converse uses coordinate preservation. General Rust preparation and oracle correspondence remain open.

The [serial mint proof](development/mint-proof.md#serial-mint-histories) reconciles the increase in public supply with accepted amounts grouped by recipient. Refused calls contribute zero and spent identifiers stay spent. Encrypted credit requires the initial opening and Jubjub assumptions.

## Proof order

1. **Guarded effects.** The [guarded split](../proofs/ConfidentialTokenMintGuarded.lean) preserves prefix errors. The [prefix proof](../proofs/ConfidentialTokenMintFrame.lean) preserves the entering supply and amount through recipient updates. The [examples](../proofs/ConfidentialTokenMintExamples.lean) cover an existing memo, epoch 5 advancing to 6, a stale epoch, the last representable sum and first overflow.
2. **Whole source operation.** [Entrypoint.run](../Noctium/Semantics.lean) connects disclosure checks, circuit execution, guarded effects and returns. [Account framing](../proofs/ConfidentialTokenMintAccountFrame.lean) protects other accounts. [History](../proofs/ConfidentialTokenMintHistory.lean) advances the epoch and prepends the memo. A [supply observer](../proofs/ConfidentialTokenMintObserver.lean) recovers the exact minted amount. Production authorization and privacy for other observers stay open.
3. **Production compiler.** For the pinned mint build, the [comparison proof](development/mint-proof.md#comparison-reuse-and-processor-execution) connects source success to the same ledger update and modeled Impact output under both compiler modes. The [preview proof](../proofs/ConfidentialTokenMintPreview.lean) derives both header fields from agreed caller inputs and a serialized ledger preview. The [memory proof](../proofs/ConfidentialTokenMintProcessorReplay.lean) uses allocated wires from a finished typed run. Given matching ledger reads, the [accepted mint theorem](development/mint-proof.md#one-accepted-processor-run) ties those fields to the caller count, supply and recipient credit. The [funded local replay](development/confidential-token.md#funded-cross-contract-mint-on-localnet) rebuilt all 43 caller fields and 300 mint fields and matched both attached calls before finalization. The [entrypoint rewrite theorem](../proofs/ConfidentialTokenMintProcessorChecks.lean) preserves modeled execution across range and assertion removal and comparison reuse under checked decoding. BoundedScalars exercises two removed checks and two emitted copies. The [ledger read proof](../proofs/LedgerReadTranscript.lean) derives the bounds for UInt128 and fixed-byte record reads from authenticated public groups. Upstream processor coverage and ledger authentication remain separate obligations. Check dropped assertions and changed writes. Independent deployment certification remains open.
4. **Reuse.** The [transfer and direct burn proofs](development/confidential-token.md#transfer-and-direct-burn) cover transfer conservation and equality between the encrypted debit and public supply decrease on direct burn under their stated assumptions. Delegated burn binds the caller to the account hash and registered encryption key. Under the curve model, the [stored escrow debit](../proofs/ConfidentialTokenBurnFromLedger.lean) equals the public supply decrease. The [approval and burn proof](../proofs/ConfidentialTokenApproveBurn.lean) shows both encrypted copies start at the approved amount and agree on the remainder after an immediate delegated burn for the same pair. [Replacing an allowance](../proofs/ConfidentialTokenApproveReplacement.lean) after any number of consecutive delegated burns for the pair refunds only the unspent amount. A positive burn rules out reuse of the original plaintext total. Under the curve and oracle assumptions, the [same owner secret](../proofs/ConfidentialTokenEscrowHistory.lean) reads each memo across arbitrary successful replacements and delegated burns for the same pair. The [mixed history proof](../proofs/ConfidentialTokenEscrowConservation.lean) shows liquid funds plus the current allowance and all delegated burns equal the initial available total, even across replacements. [Credit memo clearing and six views](../proofs/ConfidentialTokenEscrowFrame.lean) preserve this accounting between calls. Given the final cell encoding, the [native supply getter](../proofs/ConfidentialTokenEscrowSupplyNative.lean) accepts exactly the initial supply minus cumulative burns. The [delegated burn ledger proof](development/confidential-token.md#delegated-burn-ledger-execution) connects all 93 scheduled operations, from public argument checks and registered keys through the escrow read, counter update and supply debit. The proof covers creation of both a missing owner map and a missing spender counter. The first spend requires counter one. Later spends require the previous counter plus one. The [program check](../proofs/ConfidentialTokenBurnFromNativeProgram.lean) compares all 669 decoded instructions and their operands against an ordered reference. Given a satisfying assignment and the Jubjub model, the spender ciphertexts open to balances differing by the public supply debit. The opening secret generates the registered spender key. For a matching owner secret, agreement between the two encrypted balances survives the update. The memo mask and packing of all three private byte blocks are checked. Separate private blocks determine the caller hash and opening secret. The seed, both public addresses and spend epoch determine the domain-separated randomizers. The [ledger-based constructor](../proofs/ConfidentialTokenBurnFromCompleteWitness.lean) reads five modeled slots and constructs both input streams and all 669 circuit rows. Given successful reads, oracle calls and opening checks, satisfaction requires and follows from sufficient balance and supply and the next spend counter. The [source run proof](../proofs/ConfidentialTokenBurnFromSourceRun.lean) links the encoded ledger and checked call to both debit bounds, the caller, registered spender key, stored escrow and updated supply. The [counter proof](../proofs/ConfidentialTokenBurnFromEpochSuccess.lean) derives the next counter and circuit satisfaction from source success under the encoding, read, call and oracle checks. [Consecutive burns](../proofs/ConfidentialTokenBurnFromEpochHistory.lean) advance the same pair’s counter once per call and reject immediate reuse. The [artifact theorem](../proofs/ConfidentialTokenBurnFromFullSuccessor.lean) connects 18 guards and 93 operations to the caller, supply, selected escrow and counter. Lean derives all 11 escrow outputs from the source trace. All 12 modeled successor slots match the encoded source result, including the order of both updated maps. Across [qualified burn sequences](../proofs/ConfidentialTokenBurnFromArtifactHistory.lean), the modeled supply decrease equals the sum burned. The [equivalence theorem](../proofs/ConfidentialTokenBurnFromExact.lean) covers both directions. For checked artifact bytes, an encoded entering ledger and the Midnight field modulus, a satisfying assignment with an accepted plan exists exactly when the matching ledger read and source call succeed. It assumes no hash or curve law. The [map from circuit wires to plan operands](development/confidential-token.md#delegated-burn-equivalence) is written by hand and checked, not derived from the artifacts. A [generic theorem](development/confidential-token.md#token-call-equivalence) covers fifteen of the sixteen token entrypoints in both directions without that map. `mint` has its own theorem with more premises. [Four native cases](development/confidential-token.md#delegated-burn-native-comparison) match both input streams, Impact groups and updated escrow fields. Two consecutive burns carry verified K16 proofs in one unfunded native intent. General native oracle correspondence remains open. The [eligibility escrow pilot](development/eligibility-escrow.md) has a source proof across retries, a linked native proof pair and a synthetic funded receipt. The [shared atomic rule](../proofs/EligibilityEscrowAtomicPair.lean) ties fresh commits to both source successors and preserves both ledgers and spent IDs on refusal. Host authentication and independent author review remain open. The [Verity example in the authoring plan](https://github.com/awjreynolds/noctium/issues/100) informs proof style. Noctium's evaluator, compiler output and Midnight receipts determine what we claim.

## Six outcomes and how to measure them

The G numbers refer to the existing [release gates](compatibility/GOAL.md#delivery-goals-and-exit-gates). These outcomes share proofs. They do not form six parallel backlogs.

| Outcome | Evidence for completion | Existing work |
| --- | --- | --- |
| Financial correctness (G2, G4) | Prove transfers conserve value, only authorized mint and burn change supply, and failed calls commit no change. For a lending pilot, define prices, rounding, liabilities and oracle freshness. Prove authorized withdrawals preserve solvency and each required collateral ratio under stated price assumptions. Reject stale prices and a one-unit shortfall. | [Semantics #96](https://github.com/awjreynolds/noctium/issues/96) with its [pilot operation coverage](development/pilot-operation-coverage.md), [applications #100](https://github.com/awjreynolds/noctium/issues/100). Closed on development evidence: [privacy #98](https://github.com/awjreynolds/noctium/issues/98) |
| [Verified composition](development/composition-evidence.md) (G3, G4) | Prove one committed mint advances the caller count exactly once and increases supply and recipient credit by the same amount. Bind both deployed identities and ordered arguments. Show replay, wrong recipient and callee failure leave no partial commit. Repeat with independently authored accounting or escrow. The [ticket pair](development/ticket-pair-evidence.md) repeats it on a development ledger with two project contracts, and a joint theorem covers both emitted circuits. Independent authors remain open. | [Cross-contract invariants #105](https://github.com/awjreynolds/noctium/issues/105) |
| Full native coverage (G1–G4) | Track each pinned instruction, type and ledger operation from typed source to checked native behaviour, including features beyond Compact. Record admitted combinations, rejections, proofs, ledger results and gaps separately. Complete every applicable row or document a supported replacement for deprecated behaviour. | [Coverage #25](https://github.com/awjreynolds/noctium/issues/25), [certificates #97](https://github.com/awjreynolds/noctium/issues/97) |
| Lower proving costs (G1, G6) | Prove preservation on the baseline and optimized relations. Measure rows, circuit size, proof-generation time and peak memory on identical inputs and hardware. Publish regressions. Claim a speedup only from repeated timing measurements with unchanged public bindings and failure behaviour. | Closed for one operation in [costs #74](https://github.com/awjreynolds/noctium/issues/74). Open: [optimization #93](https://github.com/awjreynolds/noctium/issues/93) |
| Independent audit (G6) | A second party replays exact Lean propositions in a fresh kernel, checks axioms, rebuilds the artifact and verifier key, and matches a finalized operation from a redacted bundle. A substituted artifact or receipt must fail. The [release manifest](development/release-manifest.md) describes the Ledger 9 commit it names and was not rebuilt for this change. Its Linux build and an independent builder remain open. | [Reports #95](https://github.com/awjreynolds/noctium/issues/95), [identity #101](https://github.com/awjreynolds/noctium/issues/101), [review #102](https://github.com/awjreynolds/noctium/issues/102) |
| SDKs and embedded execution (G5) | Replay one authenticated witness-to-receipt flow across named hosts. Start embedded qualification with a Node-free witness and receipt check. Before running, pin the device, workload, RAM, storage and latency limits. Publish measured peaks and p95 latency, reject altered receipts and recover from interruption. Identify any remote prover and its trust boundary. | [Host reports](development/host-conformance.md), [host qualification #99](https://github.com/awjreynolds/noctium/issues/99), [unified TypeScript SDK #2668](https://github.com/awjreynolds/noctium/issues/2668) |

Lending and embedded targets are proposed pilots. Choose their economic assumptions and hardware budgets before qualification. Neither blocks the first proof.

## One TypeScript client for Node.js and browsers (G5)

The [unified SDK](https://github.com/awjreynolds/noctium/issues/2668) now runs the same strict TypeScript client on Node 24 and Chrome. [Lean generates the types and codecs](development/portable-artifacts.md#generate-typescript-from-lean) from the checked contract. Host setup supplies wallet, network and storage providers. Renaming a Lean input breaks the stale caller during type checking.

The [Ledger 9 development replay](development/typescript-sdk-replay.md) used one private package and one generated ScalarWitness.claim binding. The original four runs finalized at height 8. Later runs on independent ledgers reached different heights with the same final state digest and one private commit each. Both hosts recovered the original transaction after a lost acknowledgement. In the audited runs, whose Ledger 9 record is deleted, the inclusion receipt stayed the same as the finalized head advanced from 8 to 9 on Node and 10 to 11 on Chrome. Both hosts also lost the first journal acknowledgement, the submission acknowledgement and the private commit response in one call, and committed once after recovery. On Ledger 10 these steps need evidence. The package exports proof hosts. The transaction drivers run inside trusted development workers.

The [four-ledger audit](development/typescript-sdk-replay.md#independent-receipt-audit-18-december-2026) rechecked all eight inclusions before teardown. A separate Rust process verified each call against the deployed key and rejected changes to all 22 statement fields. The development edition linked the emitted files to checked declarations and the K7 processor comparison. That edition was for Ledger 9 and is deleted. Release approval stays open.

The [browser journal rejection replay](development/typescript-sdk-replay.md#browser-journal-rejection) covered four more ledgers and eight public receipts. IndexedDB saved the private write before the provider threw. Recovery retrieved the cached receipt, and each call committed private state once. A host checker compared 26 TypeScript reports and seven native reports across 122 distinct deployments, 276 transaction IDs and 276 extrinsic hashes. Those reports were of Ledger 9. They and the checker are deleted. The [interruption replay](development/typescript-sdk-replay.md#interrupting-the-second-call-before-private-commit) stopped the second Call after acceptance. Both hosts recovered total 18 with one private exchange and no repeat exchange on reload. The [call-only host](development/typescript-sdk-replay.md#recovering-a-committed-second-call) reopened the second committed Call from its own checkpoint on Node and Chrome. Both read total 18 without resubmission. The [second call replay](development/typescript-sdk-replay.md#finalizing-a-second-call-after-recovery) used the recovered state on both hosts. All four networks finalized total 18 after total 14. Each call committed private state once. The [worker restart replay](development/typescript-sdk-replay.md#restarting-a-worker-with-a-saved-contract) reopened the original deployment and began a fresh witness on both hosts after the recovered commit. Cancellation at the first read left both journals unchanged. The [transaction host replay](development/typescript-sdk-replay.md#pending-lookup-cancellation) cancelled a pending lookup on both hosts, retried a provider refusal on the original deployment and committed the accepted call once. The [retained target run](development/typescript-sdk-replay.md#retrying-from-the-deployed-state) retried from the same verified checkpoint after the staged lookup failed on both hosts. The [staged refusal replay](development/typescript-sdk-replay.md#staged-witness-refusal) checked a failed lookup before a successful call on four fresh development ledgers. [Recovery dispatch](development/typescript-sdk-replay.md#recovery-dispatch) requires a valid transaction ID before either adapter contacts a driver. The [wallet cancellation replay](development/typescript-sdk-replay.md#wallet-cancellation-and-concurrent-submission) covers the revised package on four fresh ledgers. The [terminal replay](development/typescript-sdk-replay.md#lost-terminal-acknowledgement) checked signing refusal and recovery after a lost final journal acknowledgement on both hosts. Chrome also [rejected a stale revision and a wrong digest](development/typescript-sdk-replay.md#crossed-terminal-acknowledgements) before recovery. [Node retained the pending request](development/typescript-sdk-replay.md#node-terminal-retry) after refusing a stale revision and a crossed reply ID. Every replay in this paragraph ran on Ledger 9 and [needs new evidence on Ledger 10](development/typescript-sdk-replay.md#runs-not-repeated-on-the-current-build).

The [named-result SDK qualification](development/typescript-sdk-replay.md#scalar-recovery-with-the-named-result-sdk)
checked all six readbacks and 589,824 inputs. On Ledger 9, Node and Chrome each
completed normal and lost-acknowledgement runs on separate ledgers.
The interrupted Node process recovered after acceptance. A separate
rebuild matched the package and all 32 build inputs. The later
[Linux runs](development/typescript-sdk-replay.md#linux-qualification-results)
replayed the proofs for all six operations and submitted transactions for
`ScalarWitness.claim`. The other five operations have no Linux transaction
run. The 24 strict release checks remain open.

The [SDK inventory](development/sdk-operation-coverage.md) lists six operations. [ConstructorPreflight.inspect](development/proof-profiles.md#constructorpreflightinspect-development-profile), ScalarWitness.claim, [PairWitness.claim](development/proof-profiles.md#pairwitnessclaim-development-profile) and [PairCallArguments.claim](development/proof-profiles.md#paircallargumentsclaim-development-profile) each have four development proofs. PairCallArguments requires the caller to authenticate the ordered argument header. The [pair argument proof](development/proof-profiles.md#pair-argument-elaboration) shows why. Changing the request flag preserves the successful return and ledger update for two different inputs. [Two further reports](development/proof-profiles.md#caller-and-initializer-obligations) cover claim inspection and parsed constructor inputs. The six base reports record 24 development proofs. The [constructor](development/sdk-operation-coverage.md#constructor-conformance), [inspection](development/sdk-operation-coverage.md#inspection-abi), [scalar](development/sdk-operation-coverage.md#scalar-conformance) and [pair and caller](development/sdk-operation-coverage.md#pair-and-caller-conformance) replays add one scoped ABI proof per operation. Six fixture elaboration proofs bring the checked total to 36. Each operation has a retained deployment identity. All eight roles per fixture have development evidence. The [24 strict diagnostics](development/sdk-operation-coverage.md#read-the-findings) identify the remaining policy review, processor agreement, host behavior and deployment qualification gaps.

The [funded pair replay](development/sdk-pair-deployment-replay.md#independent-inclusion-check) settled the K9 caller and K9 claim in one transaction on a Ledger 10 development network. A separate process checked the included transactions against their canonical bytes. The offline join rejected a changed request flag even with an unchanged result and ledger update.

A [read-only PairWitness audit](development/sdk-pair-deployment-replay.md#independent-pairwitness-receipt-and-proof-audit) independently verified the deployment, call proof and public total on a fresh development ledger. The client supplies the separate private journal evidence.

The [installed PairWitness client](development/typescript-sdk-replay.md#funded-pairwitness-recovery-on-node-and-chrome) recovered the same claim after a lost submission acknowledgement on Node and Chrome. Both hosts committed one private write and verified the public total of 14. Both runs used Ledger 9 and [builds of 20 December](development/typescript-sdk-replay.md#runs-not-repeated-on-the-current-build). There is no Ledger 10 run yet.

The [named result replay](development/typescript-sdk-replay.md#recovering-a-named-call) checked PairCallArguments on Node and Chrome. Uninterrupted calls returned the declared amount. After a lost acknowledgement, both hosts recovered the original receipt and read the finalized total without another broadcast. These runs used Ledger 9 and [builds of 20 December](development/typescript-sdk-replay.md#runs-not-repeated-on-the-current-build). There is no Ledger 10 run yet. A [separate Rust process](development/typescript-sdk-replay.md#independent-named-call-audit) verified the deployed key and proof for each of four fresh calls in those builds.

The [two-writer replay](development/sdk-pair-deployment-replay.md#replay-one-funded-call-with-two-private-writers) finalized one funded call with independent caller and callee journals. Three fresh processes checked recovery after a lost caller reply and confirmed zero exchanges on terminal replay. A [separate replay](development/sdk-pair-deployment-replay.md#interrupt-the-caller-before-its-first-reply) recovered both writes after SIGKILL at the same boundary. The caller fixture sits outside the six-operation registry. Joint atomicity and production qualification remain open.

The [scalar processor comparison](development/sdk-operation-coverage.md#scalar-processor-comparison) checks 512 callback schedules against Lean, Rust and the installed WASM witness. The K7 run verified 16 proofs and rejected 496 invalid assignments during preprocessing. The [two pair operations](development/sdk-operation-coverage.md#pair-processor-comparison) each matched 128 cases, including 32 verified proofs with separately pinned keys. The [caller and inspect comparison](development/sdk-operation-coverage.md#caller-and-inspection-processor-comparison) verified 72 K8 caller proofs and six K7 inspect proofs. The native checker refused 18 inspect calls. The [new ScalarWitness replay](development/typescript-sdk-replay.md#scalar-recovery-with-the-processor-replay-build) checked six deployments and 16 receipts across Node, Chrome, Rust and C++. A [funded Chrome test](development/typescript-sdk-replay.md#terminating-a-funded-chrome-writer) terminated the writer after durable uncertainty and recovered the same call in a fresh worker. A [fresh Chrome process](development/typescript-sdk-replay.md#recovering-after-chrome-main-process-termination) reopened the same journal after SIGKILL and submitted only the follow-up. Both Chrome runs were on Ledger 9, and there is no Ledger 10 run yet. General processor agreement stays open.

A [second Chrome restart](development/typescript-sdk-replay.md#chrome-restart-after-second-call-acceptance) recovered an accepted ScalarWitness call after finality advanced from block 10 to 11. Recovery applied one private exchange and submitted no transactions. This run used Ledger 9 and a [build of 20 December](development/typescript-sdk-replay.md#runs-not-repeated-on-the-current-build). There is no Ledger 10 run yet.

[Agent reviews](development/sdk-operation-coverage.md#agent-reviews-of-the-development-policies) now cover all six SDK policies. No human or outside review is recorded. Qualification checks the reviewed profiles and supporting files before ledger replay.

The [scalar specification review](development/sdk-scalar-policy-review.json) covers successful source calls. The provider sees the seed twice and a failure reveals callback validity. The [journal model](development/typed-witnesses.md#sdk-store-retries) covers commit and conflict retries under an explicit observer. The [pre-broadcast driver](../proofs/SDKPersistenceDriver.lean) matched Rust on 54 schedules, including stale revisions and cancelled attempts. [Transaction assurance](https://github.com/awjreynolds/noctium/issues/2673) still needs host evidence. No proof shows that the Rust or IndexedDB stores implement the Lean journal model. [#98](https://github.com/awjreynolds/noctium/issues/98) closed on 23 December 2026 with development proofs for named observers. [Qualification](https://github.com/awjreynolds/noctium/issues/2675) also requires an approved operation profile under [#95](https://github.com/awjreynolds/noctium/issues/95).

The [private counter binding](development/portable-artifacts.md#generate-typescript-from-lean)
preserves qualified witness names. The generated caller exercised private
reads and typed replies in memory. The [Rust replay](development/typed-witnesses.md#private-counter-recovery-on-ledger-10)
settled two increments on one Ledger 10 deployment. Both calls recovered
after lost submission acknowledgements and committed once after finality.
The [installed TypeScript replay](development/typed-witnesses.md#installed-counter-client-in-node-and-chrome)
repeated both increments in Node and Chrome on separate Ledger 10 development nodes.
Each retry preserved the original inclusion and issued no further private exchange.
The [map counter](development/typed-witnesses.md#recovering-a-map-on-two-hosts)
adds generated Native-to-Bool lookups. Node and Chrome recovered both
increments and checked present and absent keys on finalized snapshots.
The two hosts produced identical state bytes at each step on Ledger 10.

The [inspection ABI replay](development/sdk-operation-coverage.md#inspection-abi)
matched all 262,144 combinations of UInt16 amount, permission and spent flag
across Lean and the generated TypeScript binding. Ten checked declarations
cover the record layout, round trips, accepted updates and refusals.
Rust accepted 65,536 calls and refused 196,608 across the generated inputs.

The [constructor argument proofs](development/sdk-initializer-elaboration.json)
characterize which source bindings produce both initial writes. They
connect the selected UInt16 seed to a canonical host argument. The source
uses the first matching name, so duplicate source bindings and duplicate
host fields require separate treatment.

On Ledger 9, the [repeat recovery audit](development/typescript-sdk-replay.md#repeat-recovery-audit) used the same reviewed SDK build on four fresh development ledgers. It needs new evidence on Ledger 10. The [constructor history comparison](development/sdk-operation-coverage.md) pairs twelve checked propositions with a bounded Rust comparison of 294 call attempts. The local and Linux qualification scripts default to development evidence. The strict SDK policy reports all 24 open diagnostics before transaction replay. On Ledger 9, both [20 December Linux runs](development/typescript-sdk-replay.md#linux-qualification-results) passed the development policy. Linux runs on Ledger 10 are open. The [constructor check](development/sdk-initializer-deployment.json) compares all 65,536 generated input frames and checks tagged deployment actions for seeds 0, 19 and 65,535.
Both deployment builders matched an [independent encoder](development/sdk-operation-coverage.md#constructor-deployment)
for every UInt16 seed using fixed test entropy. This establishes the
constructor fixture’s byte identity.
The [funded constructor replay](development/sdk-operation-coverage.md#constructor-deployment)
matched each tagged action to a finalized deployment, its initial cells
and its installed inspect verifier on Ledger 9.
The [funded inspection replay](development/sdk-operation-coverage.md#funded-inspection-after-deployment)
then checked the allowed call at each seed and both local refusals against
finalized state. The verifier rejected all 120 altered statements.
A [generated Node client](development/sdk-operation-coverage.md#generated-inspection-client)
also completed the three deployments and calls through a test transport.
The original transaction host requires a unit result. The
[result hosts](../sdk/typescript/README.md#use-the-transaction-host-inside-a-worker)
accept a declared return through the generated codec. The funded
PairCallArguments replay covered this path on Ledger 9 with a build of 20 December.
There is no Ledger 10 run yet. The inspection client above
used a test transport.

The [SDK theorem reports](development/proof-profiles.md#elaboration-reconstruction-and-caller-outcomes)
give exact statements for 46 boundary proofs and 110 supplementary proofs.
The scalar replay constructs a report for every pair of input bytes under
explicit compiler checks. The [clean build](development/sdk-clean-build.md)
reproduced all 27 SDK outputs and four scalar proof roles on one host.
The [paired compiler runs](development/sdk-rewrite-measurements.md) preserved
five SDK circuits. A separate control, `BoundedScalars.apply`, saved 12 rows
without a measured proof speedup.

The [registration replay](development/sdk-operation-coverage.md#scalarwitness-registration-and-translation-checks)
connects both ScalarWitness source decoders to the bound host plan and
the six emitted files. Five more theorems cover a restricted family of
programs. The executable checks 24 variants. The strict review lists 24 open SDK diagnostics.

The [callback proofs](development/sdk-operation-coverage.md#recorded-callbacks-and-sdk-fields)
connect Lean's recorded replies to the SDK fields. Under checked replay
and control gates, [a successful host frame](../proofs/SDKScalarSuccessfulReplay.lean)
matches an exact replay from a pure provider. A complete record alone
does not establish success. Both lookup replies must match the expected byte.

The [independent reply checks](development/typescript-sdk-replay.md#independent-callback-replies)
cover six refused sequences in each installed client and retries on the
native session. The model checks all 32 combinations of correct and
incorrect replies for the selected input.

On Ledger 9, the [second-call restart](development/typescript-sdk-replay.md#second-call-across-node-processes)
reopened an accepted call after the Node writer exited. The next process
committed once and reloaded the same receipt without another exchange.

Also on Ledger 9, Node and Chrome [rejected delayed journal writes](development/typescript-sdk-replay.md#delayed-acceptance)
after losing an acknowledgement. Each host recovered one private commit.
Both also [interrupted pending progress callbacks](development/typescript-sdk-replay.md#pending-transaction-progress)
before submission and after a durable commit. The [revoked-read replay](development/typescript-sdk-replay.md#revoked-reads)
covers four fresh deployments with normal and lost acknowledgements.
The restart and these three replays need new evidence on Ledger 10.
A [generated binding test](../sdk/typescript/test/generated-read-epoch.mjs)
interrupts a pending total read with recovery or cancellation.

On Ledger 9, a [four-host replay](development/native-k7-audit.md) checked Rust and C++
after lost submission acknowledgements, plus Swift on macOS and Android
on an API 35 ARM64 emulator after acknowledged submissions. The comparison
with four Node and Chrome deployments checked 16 receipts and the same
two public states for ScalarWitness.claim. A [second run](development/native-k7-audit.md#losing-the-call-submission-reply-on-all-four-hosts)
checked lost submission acknowledgements on all four native hosts. Both runs need new
evidence on Ledger 10.

On Ledger 9, [PrivateClaim K9](development/private-claim-hosts.md) also passed offline
proof generation and SDK verification in Rust, C++, Swift and Android.
Each host used a fresh local deployment. The Rust state replay separately
checked the audited address. In [two live K9 runs](development/private-claim-receipt-replay.md#retained-development-evidence),
Rust, C++ and Swift on macOS and Android on an emulator each finalized one
deployment and one claim. A separate Rust auditor checked all eight receipts
on four disposable ledgers. A [third K9 run](development/private-claim-receipt-replay.md#recover-a-rust-call-after-losing-the-submission-reply)
withheld the Rust call submission reply. A fresh client recovered the same
sealed transaction without a wallet seed or another submission. Four [further recovery runs](development/private-claim-receipt-replay.md#retained-development-evidence)
covered all four hosts. Each proof verified and the 75 public operation
fields matched the archived digest. The comparison excludes two proof-specific
fields. Across nine ledgers the auditor checked 18 receipts. The live K9 runs need
evidence on Ledger 10.

The [Foundation replay](development/proof-profiles.md) checks the manifest
and both registered proofs for PrivateClaim.claim and BoundedScalars.apply.
A separate [32-statement report](development/foundation-supplement.json)
covers the claim Impact plan, retries after intervening claims at the source
and decoded VM levels, and bounded scalar inputs from raw configuration
bytes through the decoded input map.
The [five execution proofs](development/foundation-source-execution.json)
connect each named source entrypoint to its typed implementation and check
four incorrect name combinations.
Strict mode still lists nine unmet requirements for each operation.

## Outstanding evidence

- [Contract maintenance](development/big-bang-11-handoff.md#contract-maintenance-boundary)
  supports single-key rotation, authenticated circuit insertion and removal,
  and locking. A [funded upgrade](development/staged-verifier-upgrade.md)
  preserved a changed scalar at the same address across verifier replacement.
  [Rust recovery](development/big-bang-12-handoff.md) resumed both verifier
  replacement and locking after lost broadcast acknowledgements and again
  before the private commit. Neither transaction required another submission.
  [Node recovery](development/big-bang-12-handoff.md#node-maintenance-recovery)
  committed replacement from `Submitted` and locking from `AwaitingCas`.
  The [installed SDK](development/big-bang-12-handoff.md#installed-sdk-recovery)
  repeated both recoveries on a fresh ledger with all 26 package files checked.
  In the [Node proposal run](development/sdk-staged-upgrade-proposal.json) on
  Ledger 10, Node submitted the verifier replacement and the lock once each. In
  the [run's code](../runtime/src/localnet/staged_upgrade_node.rs), a separate Rust
  process holds the owner key and signs. A [layout migration](development/layout-migration.md) converted two
  stored bytes to one 16-bit cell after a signed upgrade, on one local ledger from the
  Rust host. That run was an earlier trial, and a record for the merged code is still to
  come. It covers scalar cells only and keeps the number of cells. Collections,
  other hosts and browser maintenance still need separate evidence.

- Replaying a finalized transaction and its charged state on a second node needs new evidence on Ledger 10 ([#2665](https://github.com/awjreynolds/noctium/issues/2665)). [#791](https://github.com/awjreynolds/noctium/issues/791) is closed because its transaction cannot be repeated: the signed transaction, the bound prediction and the matching node archive are unavailable.
- The [Android SDK](development/android-1598-qualification.md) passed authenticated [List](development/android-list-pages-1378.md), [Map](development/android-map-pages-1379.md) and [Set](development/android-set-pages-1380.md) paging on synthetic snapshots. The [Android/Rust proof replay](development/android-rust-k7-replay-1663.md) used the same AAR and matched all 20 compared transcript fields. All of these passed again on [22 December](development/android-1598-qualification.md#current-main-run-2026-12-22) at `28361bcc`. A [rerun](development/android-1598-qualification.md#refusal-rerun-2026-12-22) at `0889b1d8` paired each page refusal with an accepted call. Both runs predate the native code for [Node maintenance proposals](development/big-bang-13-handoff.md). A finalized one-time claim from the emulator needs evidence on Ledger 10. Coverage is limited to an API 35 ARM64 AOSP emulator. Physical devices still need separate evidence.
- [Private OpaqueBytes disclosure](https://github.com/awjreynolds/noctium/issues/1602) has a [source release proof and native proofs](development/opaque-byte-map.md#opaquebytes-witness-release) for empty bytes and `[0, 255, 0]`. The [ordinary Cell test](development/opaque-byte-map.md#finalized-witness-cell) finalized five local transactions using the suffix codec. Both reads recovered the exact input and preserved the prior state. Wider compiler preservation and public deployment remain separate.

## Later work, not scheduled

**Run example applications with Noctium contracts on a real Ledger 10 network.** This is still to be built. It is outside the current roadmap goal and its release gates.

- **Why.** Nobody has yet run an existing Midnight application with its Compact contract swapped for a Noctium one on a real ledger with real proofs.
- **Start when.** Midnight's example applications have a Ledger 10 release, so that we do not have to upgrade them ourselves.
- **Done when.** The application code is unchanged apart from the contract swap and any listed configuration. The contract deploys on a local Ledger 10 network and its calls finalize with real proofs. With the host checks bypassed, the circuit or the ledger still refuses the forbidden actions. For BBoard these are a duplicate post and removal by another user.
- **Required before.** Any public claim that Noctium is a drop-in replacement for Compact.

**Bool and UInt values have Compact's byte widths.** Noctium stores a Bool in one byte, and a `UInt n` or `UIntRange n` in the bytes that its largest value needs. [State layout](development/state-layout.md) gives the form of every type. Circuits for this form have new verifier keys, and a contract that stores these values as Field values needs a new deployment or a migration.

**Let a bundle name the published ZKIR program.** A bundle records how its zkir was built: source revision, `Cargo.lock` hash, build command and binary hash. Midnight publishes a ready `zkir-v4` without those facts, so each bundle builder still compiles Midnight's source at its tag. A bundle that names the release and its program hash would remove that build. It changes the bundle format.

## Delivery decisions

Choose the smallest missing theorem that changes a claim above. Run its Lean dependencies and focused rejection cases locally. On each merged change, record the exact proposition, assumptions, example, rejected change, revision and next unsupported boundary. Keep source proof, compiler preservation, native verification and settlement distinct. Use the [assurance roadmap](https://github.com/awjreynolds/noctium/issues/94) for release decisions.

Measure time from first edit to checked theorem and from review-ready head to green PR. Reuse unchanged evidence, run independent checks concurrently and investigate slow steps before adding infrastructure. [Full integration](../CONTRIBUTING.md#development-checks) stays available on demand. Compact serves as a diagnostic reference. The work here is contract correctness, compiler preservation and execution.
