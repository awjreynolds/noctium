# How much code stands behind a registration?

> Some results on this page are not confirmed for the current target, Ledger 10.1.0.0-rc.2 with ZKIR 4.0.0-rc.2. They were recorded with an earlier compiler build or an earlier Midnight version, or still need a review. The version of a result is known only where the page names it. The [open list](../compatibility/pending-evidence.json) names each one.

The [reading path](reading-path.md) follows registerWithKey. The 25 [named promises](core-promises.txt) cover 3,129 declaration lines. A reviewer following only those functions would miss the wallet, expression encoders, checking models and target selection. Budget 74,471 lines for the broader implementation review, plus the models for any proof used as evidence. This is a screening estimate for one path through a multi-operation compiler. It is neither an exact call graph nor a bound on all trusted dependencies.

## Where a mistake survives

Start with the author's text. Check entryCircuit because a shadowed name must resolve to the same circuit for source checks and emission. Frontend.Core.elaborateEffect and elaborateCompositePathWrite choose a state path and the order of four identically typed fields. Authoring.lowerExpr and registerWitnessCircuit choose what the secret reads and assertions mean. A later proof starting at registerEntry sees the result of elaboration. Check the text against the term even if the kernel accepts every theorem.

Disclosure.entrypoint checks public sinks in the typed program. Witness.bindEntrypoint, WitnessExecution.advance, Session.advance_accounted and Session.step choose host inputs, requests and replies. PreparationCursor.finish constructs the private transcript. A proof tells a verifier nothing about another copy sent to a provider or retained in a diagnostic. Check the observer and the actual host. A remote proof request includes the preimage in proof/service.rs at private_proof_wire_payload. The local proving path does not need this export.

Impact.stateSlot, compositeWritePathOps, pathWriteCompositeOps, appendEffectWithActivity and Op.fieldGroups choose the location, payload, activity and order. Zkir.lowerPrunedEntrypoint and Native.expectedEntrypoint both reach Impact.lower. A shared error there survives agreement with Native.validate. Read NativeMeaning.normalize and the compiled replacements for Term.equal, dagStats and boundsCovered. A kernel theorem about the reference definition leaves a separate correspondence question for each replacement.

Zkir.lowerExpr interprets expressions, lowerLedgerOperations binds fields, and lowerEntrypointBody chooses public returns. NativeProducer.validateInstruction checks instruction shapes and tracked terms. Compiler.operationJsonBare, nativePlanJsonChecked and compileArtifacts select the serialized plan and file pair. A consistent pair for the wrong entry still needs a source identity check.

In Rust, follow artifacts.rs and proof/prepared.rs from the authenticated bundle to from_witness_inputs. Review root_layout.root_path, PreparationCursor.execute_next, finish, check, checked_prove and verify_service_response. A verifier checks the supplied key and statement. Someone must select the intended contract, state, key, binding and public effects. A valid response for a different selection does not establish the author's intent.

## Count the checks separately

Run `python3 -B scripts/review-surface.py` from the root with ast-grep on PATH. Use `--inventory` for class, path, first line, symbol and size. Use `--large` for the size ranking. Counts below are physical declaration spans. Embedded blank lines count. Files outside the three measured trees, external packages, toolchains, keys, prover internals, node and user host are outside the totals.

| Boundary | Lines | How to read the count |
| --- | ---: | --- |
| Compiler and source support | 40,276 | The compiler and token import closure has 63 local modules including the roots. Count non-theorem declarations in the measured trees. Imported elaborators run during compilation, so retain unused branches in the budget. |
| Native runtime | 34,916 | Walk library module declarations, then follow function call names from cursor, witness, bundle, assembly and proof roots. Count each Rust body line once. |
| Kernel | 46,273 | Theorem, lemma and example spans in the union of the compiler imports and the 275 registration proof imports. Review statements, axioms and target definitions before discounting proof bodies. |
| Replay model | 10,361 | Additional non-theorem declarations in the registration proof imports. These define decoding, acceptance and evidence. The kernel checks proofs about these definitions, not their fidelity to Midnight. |
| Midnight verification | 18 | The local proof producer in proof/service.rs at prove_locally returns bytes checked by checked_prove. These lines overlap the runtime. Discount only for proof validity, never for secrecy. The 22 lines of verify_service_response still select and invoke verification. |
| Independent rebuild alone | 0 | No source-to-effect decision becomes safe solely because the same build reproduces a file. A rebuild detects replacement or drift relative to authenticated bytes. |

The first two rows form the implementation estimate. The last two are overlays. The 25 named declarations also overlap the first two rows. The replay model needs separate review if relying on the equivalence. The command counts top-level Lean declarations after blanking comments and literals. Syntax extensions, local definitions and command boundaries limit precision. Rust uses ast-grep function spans and a name search after masking literals. Multiple methods called check or new enlarge the result. Trait dispatch, callbacks, imported code, macros and data definitions can escape the search. Compare the inventory with a compiler-resolved call graph before setting a release limit.

For a concrete replay boundary, inspect scripts/proofs/TokenCallNative.lean at subject. It demands check on both byte arrays. ConfidentialTokenNativeExact.check uses compileEntry, agrees and publishes. Under the theorem premises, a different emitter producing passing bytes need not be trusted for modeled call behavior. For example, the 307 lines of Zkir.lowerExpr, 7 of lowerLedgerOperations, 2 of bindPublicGuarded and 181 of operationJsonBare total 497 lines behind this conditional check. No discount applies here without successful replay. The model excludes host side channels. Pruning has narrower support from pruneEntrypoint_run, pruneEntrypoint_validate and pruneEntrypoint_disclosure.

## Code to challenge before moving

A whole-tree Lean name search found only the private definitions below. These are dead-code candidates, pending compilation and a check for reflective use. Their combined size is 53 lines. No deletion follows from a name search.

| File | Names and declaration lines |
| --- | --- |
| Backend/Zkir.lean | lowerComputedBytes32ByteAt (16) |
| Compiler.lean | alignedExpressionJson (13) |
| Frontend/Core.lean | checkNominalBytes32Argument (7), resolveNominalEnumType (6), readCompositeField (5) |
| Authoring.lean | expressionIdentifierName (4) |
| Backend/NativeProducer.lean | bytes32FromChunksTerm (2) |

These declaration bodies match after removing the definition name and masking comments and literals. Compare namespaces and implicit parameters before sharing them. The sizes are per copy.

| Pair | Lines each |
| --- | ---: |
| ConfidentialTokenBurnForwardEffects.checks and ConfidentialTokenBurnKey.burnChecks | 18 |
| ScalarExpressionUIntMul.asNativeStep and ScalarExpressionUIntSub.asNativeStep | 15 |
| ScalarCircuit.scalarTypeOfCanonical and ScalarEntrypointSeedFrame.scalarType_of_canonical | 12 |
| ConfidentialTokenBurnFromOpening.openingSteps and ConfidentialTokenBurnFromSourcePrepare.openingSteps | 11 |
| ScalarCircuit.scalarCircuitInputValidationStep and ScalarSourceFrame.sourceFrameInputValidationStep | 10 |
| ScalarCircuit.scalarCircuitOutputValidationStep and ScalarSourceFrame.sourceFrameOutputValidationStep | 10 |

Compiler.compileArtifacts selects the default lowering. The separate composition prover in proof/composition.rs (prove_locally, 18 lines) shares a name with the local single-call prover. Counting a matching name as reachable overstates the registration path.

## Twenty repairs in review order

Sizes estimate lines to move or touch, not savings. Keep declaration order, names, schema order and refusal text fixed during moves. Compare all emitted files before accepting a split.

| Rank | Place and obstruction | Smallest useful repair |
| ---: | --- | --- |
| 1 | runtime/src/lib.rs:8226, execute_next spans 1,857 lines. | Isolate the index, push and insert arms first, about 160 lines. Keep the cursor update in one place. |
| 2 | Noctium/Authoring.lean:1794, lowerExpr spans 1,605 lines. | After language unification, separate byte and curve operators in groups of about 100 lines. |
| 3 | Noctium/Frontend/Core.lean:8097, elabContract spans 867 lines in a 9,632-line file. | Move state declaration handling behind one typed result, about 200 lines, after unification. |
| 4 | runtime/src/control.rs:6834, step hides which tasks reach a provider in 988 lines. | Separate request creation and resumption, about 150 lines. |
| 5 | runtime/src/control.rs:1589, expr parses 921 lines of cases. | Group scalar and aggregate parsing separately, about 200 lines first. |
| 6 | Noctium/Backend/Impact.lean:529 and 654, two matches describe the same transcript. | Put fields and fieldGroups together with one table of expected group boundaries, 229 lines plus tests. |
| 7 | Noctium/Backend/NativeProducer.lean:488, validateInstruction mixes admission and state updates in 500 lines. | Group input, output and impact checks, about 130 lines. |
| 8 | Noctium/Compiler.lean:1507, compileArtifacts mixes selection, lowering and writes in 298 lines. | Isolate the ordinary entry artifact pair, about 90 lines. |
| 9 | Noctium/Backend/Zkir.lean:5762, seven lines of emission sit among thousands of proof lines. | Separate the frame lemmas after the entry emitter, about 140 lines first. |
| 10 | proofs/ConfidentialTokenBurnFromImpactRun.lean:31, checked takes 75 lines to state. | Name the stream, key and ledger premises and state the conclusion in one sentence, about 90 lines. |
| 11 | Noctium/Frontend/Core.lean:1518, expression has 708 lines beside another expression lowerer. | After unification, keep one operator dispatch and inventory its accepted forms, about 80 lines of index work first. |
| 12 | Noctium/Frontend/Core.lean:7000, elaborateConstructor takes 571 lines. | Move the declaration checks into a separate group, about 120 lines. |
| 13 | runtime/src/lib.rs:987, evaluate handles 509 lines of values. | Separate field conversion from expression dispatch, about 100 lines. |
| 14 | Noctium/IR.lean:2821, Entrypoint.validateEffectBindings repeats state cases across 453 lines. | Gather keyed record checks with their common schema lookup, about 80 lines. |
| 15 | runtime/src/control.rs:3232, validate_native_binding mixes wire and source checks over 438 lines. | Name the comparison of ordered arguments and result slots, about 100 lines. |
| 16 | Noctium/Backend/NativeMeaning.lean:755, normalize spans 388 lines and obscures alias handling. | Separate the alias environment cases, about 60 lines. |
| 17 | Noctium/Witness/Semantics/RecordingRules.lean, recorder_safe and state_preserving hide repeated tactic search. | Give each macro a named target lemma and one expanded example, about 40 lines. |
| 18 | Noctium/Frontend/QuoteCircuit.lean:8, repeated instance setup hides which types cross quotation. | Keep a checked list of the local instances and group by type family, about 110 lines. |
| 19 | Noctium/Verification/ScalarCellNativeTranscript.lean:19, the transcript theorem needs 66 lines before its proof. | Separate assumptions about the header and the trace, about 75 lines. |
| 20 | runtime/src/localnet.rs:3940, a funded test takes 397 lines inside the adapter. | Move the test beside its fixtures after coordinating the existing refusal counts, about 400 lines. |

## Proposed gate, disabled

Today 210 Lean definitions or Rust functions exceed 100 lines. Twenty-two files exceed 2,000 lines. The three trees have 180,488, 106,692 and 128,576 lines respectively in compiler, runtime and proofs. Of 10,180 detected theorem and lemma headers, 2,805 have adjacent documentation and 7,375 lack it. Documentation presence does not establish a plain-language claim.

Compare each change to its base. Require a reason, owner and planned split for a new or enlarged function above 100 lines, a file above 2,000 lines or an increase in the measured core. Review scope changes alongside the numbers. Never count moving a root out of the scan as a reduction. Require one plain sentence for every new or changed claimed theorem, checked against its actual hypotheses by a reviewer. Use the claim registry to narrow the header count before enforcing this rule. Keep the current totals visible without failing unchanged files.

Run `python3 -B scripts/check-review-page.py` for stale backend citations and adjacent promises. The comment rules match a unique declaration by repository path and symbol from core-promises.txt. Require one adjacent doc sentence and refuse duplicate, missing or ambiguous targets. Resolve namespaces and impl owners before allowing overloaded names. Keep the ordinary comment rules everywhere else. The list only grants permission for this trace. Extending the list needs a reviewed reason.
