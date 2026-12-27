"""Print source-level review leads as TSV. Tags describe visible terms, not kernel dependencies.

Run from the repository root. Context includes active section variables, even unused
ones. Follow named predicates before relying on a closed signature. A witness for
one run says nothing about any external artifact or the production runtime.
"""

import argparse
import csv
import re
import sys
from pathlib import Path

COMMAND = re.compile(
    r"(?m)^[ \t]*(?:@\[simp\] )?(?P<private>private )?"
    r"(?P<kind>theorem|lemma|namespace|variable|section|end)\b[ \t]*(?P<name>[^\s:]*)"
)
COMMENT = re.compile(r'"(?:[^"\\]|\\.)*"|/-.*?-/|--[^\n]*', re.S)
WITNESSES = {}


def examples(module, names, evidence):
    for name in names.split():
        WITNESSES[module, name] = evidence


examples(
    "ByteTotalMigration",
    "migration_preserves_total migration_requires_prior migration_injective",
    "prior slots (width 1, value 1), (width 1, value 0), both inputs identical for injectivity; migrate_exact gives migrated 1",
)
examples(
    "ByteTotalMigration", "migration_runs_once", "migrated 1, value 1 by next_total"
)
examples(
    "ByteTotalMigration",
    "migrate_exact prior_total next_total versions_disjoint",
    "slots (width 1, value 1), (width 1, value 0)",
)
examples(
    "EligibilityEscrow",
    "release_iff release_once circuit_result effects_result",
    "funded_example: testContext, (7,33,9), escrow 33 42 0 0",
)
examples(
    "PrivateClaim",
    "state_functional_correctness effects_accept_unspent effects_reject_recorded accepted_claim_transition recorded_claim_rejects_replay eligible_claim_correct hash_trace_circuit_accepts hash_trace_expressions hash_trace_preconditions successful_source_constraints successful_source_output successful_claim_exact_state successful_source_root_and_nullifier successful_contract_root_and_nullifier",
    "fixtureContext, fixtureValues, empty map; fixture_preconditions, fixture_hash_trace, fixture_success",
)
examples(
    "PrivateClaim",
    "wrong_root_effects_rejected wrong_root_claim_rejected wrong_campaign_effects_rejected wrong_campaign_claim_rejected",
    "fixtureContext and fixtureInputs, empty map, change mismatching stored value to 1; fixture_circuit_accepts",
)
examples(
    "PrivateClaim", "successful_public_observations_equal", "fixture_observations_equal"
)
examples(
    "PrivateClaim",
    "checked_initializer",
    "root 0, campaign 1, both below Field.modulus",
)
examples(
    "PrivateClaimVerification",
    "functional privacy",
    "PrivateClaim.fixture_success and second_fixture_success (source oracle)",
)
examples(
    "BoundedScalarsVerification",
    "functional privacy apply_success_iff apply_runs_when_enabled bounded_relation_runs bounded_relation_accepts successful_apply_run_from_acceptance apply_effects_success sum_expression_eval expected_expression_eval",
    "sample_nonvacuity, sample_circuit_run and sample_apply_run: (5,2,3), total 0, result 5",
)
examples(
    "SDKScalarVerification",
    "accepted functional privacy",
    "functional:37-39, pinned modulus, request (14,3,1,1,14,1,14), ledger 0",
)
examples("EligibilityRegistryVerification", "authorize_iff", "successful_example")
examples(
    "ConfidentialTokenMintSupply",
    "mint_supply_suffix_overflow",
    "mint_supply_first_overflow_rejects: maximum plus 1",
)
examples(
    "ConfidentialTokenMintSupply",
    "mint_supply_suffix_representable",
    "mint_supply_boundary_sum_succeeds: maximum minus 1 plus 1",
)
examples(
    "ConfidentialTokenMintNativeSupply",
    "supply_complete supply_sound",
    "supply_complete with constant zero base and hash",
)
examples(
    "RangeDedupDecision",
    "run_push_drops_iff guarded_range_retained",
    "prior=[rangeRow %x 8], append width 16 for %x, condition %guard",
)
examples(
    "SDKRecovery",
    "ready_iff start_revokes immutable_pin refused_latest stale_unchanged late_sequence crossed_two_run",
    "session latest 1, pinned height 0 with empty hashes, readable; stale token 0, latest 1 cancelled for refusal, [] callbacks, matching target A and same snapshot for ready, both replies target B for crossed",
)
examples(
    "SDKPersistence",
    "first_write_iff first_retry zero_refused written_in_range lost_ack_retry",
    "empty store, bytes [], expected none, next revision 1 (zero_refused uses some 0)",
)
examples(
    "SDKPersistence",
    "retry_iff predecessor_iff",
    "revision 1, expected none, identical []",
)
examples(
    "SDKPersistence",
    "submitted_race advance_iff stale_changed_refused exhausted_refused",
    "old bytes [], new [1], revision 1 (max for exhaustion), expected current (none for stale)",
)
examples(
    "SDKJournal",
    "fresh_write_iff applied_once observer_projection two_run aligned_step history_two_run",
    "empty, fixture a r0 first, same runs, identity rename, no later requests",
)
examples(
    "SDKJournal",
    "retain retain_all delayed_retry crossed_rejected",
    "cache first receipt from fixture a r0 first, alter digest for crossed, later=[]",
)
examples(
    "SDKJournal",
    "exhausted stale_conflict before_acceptance",
    "empty with revision max and matching base for exhaustion, r1 vs r0 for stale, accepted=false for early",
)
for module in (
    "SDKScalar",
    "SDKPairCaller",
    "SDKPairWitness",
    "SDKConstructorInspect",
    "SDKPairArguments",
    "GuardedWitness",
    "SDKInitializer",
):
    examples(
        module + "Relation",
        "decode_checked decoded_iff initialize_iff malformed overflow",
        "ArtifactCheckDomains guards (proofs/ and tests/): accepted JSON; seed 0, [] malformed, 65536 overflow; zero hash and scalars",
    )
    examples(
        module + "Relation",
        "complete sound satisfies_iff accepted_iff",
        "complete with zero hash, zero scalar arguments and false choice where applicable; use resulting assignment and groups",
    )
examples("SDKInitializerRelation", "readSeed_iff", "arguments 0 and Fin value 0")


examples(
    "EligibilityEscrowLinkedAdequacy",
    "impossible_guard_progress_is_vacuous zeroFundingOutsideScope",
    "impossible: Scope requires positive funding and RequiresZeroFunding requires zero",
)
examples(
    "EligibilityRegistryAdequacy",
    "impossible_enabled_progress_is_vacuous",
    "impossible: impossibleEnabledSpecification.enabled is False",
)
examples(
    "PrivateClaimAdequacy",
    "impossible_enabled_keeps_other_obligations",
    "impossible for progress only: impossiblePolicy.enabled is False",
)
examples(
    "ConfidentialTokenMintMemo",
    "memoSourceStep_done_impossible",
    "impossible: successful step always yields",
)
examples(
    "EffectCallEffects",
    "dead",
    "impossible: Went needs either an effect or machine success",
)
examples(
    "ConfidentialTokenMintCaller",
    "circuit_ok commitment_ok claim_prepared read_route prepared_steps issued success_claim run_success rejection",
    "ConfidentialTokenMintPairExamples.source_calls: ctx, request, intent.token.address, digest 21, count 7; for rejection submit returns error",
)
examples(
    "SDKPairCallerVerification",
    "evaluation accepted dispatch_rejected functional privacy",
    "pinned modulus, transientHash returns 0, route 32 zeros, opening and amounts zero, false flag; same run twice",
)
examples(
    "SDKConstructorInspectVerification",
    "functional privacy inspect_result",
    "functional:116, permission true, ledger 65535 false",
)
examples(
    "SDKInitializerVerification",
    "functional privacy initialization accepted",
    "pinned modulus, seed 0, ledger 0 false",
)
for module in ("SDKPairWitnessVerification", "SDKPairArgumentsVerification"):
    examples(
        module,
        "functional privacy claim_result accepted",
        "functional: request (255,(0,false),(255,true)), ledger 0, pinned modulus",
    )
for module in ("EligibilityRegistryVerification", "EligibilityRegistryPrivacy"):
    examples(
        module,
        "functional privacy",
        "EligibilityRegistryVerification.successful_example; same invocation twice",
    )


examples(
    "ConfidentialTokenMintPairRollback",
    "reviewed_callee_failure_rolls_back",
    "reviewed_overflow_is_nonvacuous supplies every premise on fullSupply",
)
examples(
    "PrivateClaimHistory",
    "result preserves replay",
    "nonempty_history: keys 1, 2, 3, retry changed for key 1",
)
examples(
    "PrivateClaimLowering",
    "eligible_source_complete source_acceptance_complete native_constraints_sound source_embedding",
    "fixture_native_nonvacuity: fixtureValues, fixtureContext, zero_hash_agreement, fixture_hash_trace",
)
examples(
    "SDKInitializerOperation",
    "soundness completeness",
    "tests/ArtifactCheckDomains: ConstructorPreflight.inspect plan, pinned modulus, arguments 0 and slots 0; initialize_iff, accepted",
)
examples(
    "ConfidentialTokenMintCaller",
    "prepared_nonvacuous claim_prepared circuit_ok commitment_ok",
    "prepared_nonvacuous: opening 11, recipient byte 9 followed by 31 zeros, value 1, sum oracle gives 21",
)


for prefix in (
    "SDKScalar",
    "SDKPairWitness",
    "SDKPairArguments",
    "SDKPairCaller",
    "SDKConstructorInspect",
):
    witness = (
        "tests/ArtifactCheckDomains: matching plan and call from Lean lowering; "
        + WITNESSES[prefix + "Verification", "functional"]
        + "; constant zero hash, use native_iff for the canonical observation"
    )
    examples(prefix + "Operation", "soundness completeness", witness)
    examples(prefix + "Bridge", "native_iff", witness)
    examples(prefix + "Impact", "accepted_iff", witness)

examples(
    "SDKInitializerOperation",
    "overflow_rejected",
    "tests/ArtifactCheckDomains: ConstructorPreflight.inspect plan; pinned modulus, seed 65536",
)
examples(
    "ConfidentialTokenTotalSupply",
    "functional privacy totalSupply_run source_initial_in_domain",
    "sourceContext, [], sourceState 0; source_initial_nonvacuous; same invocation twice",
)
examples(
    "EligibilityEscrowVerification",
    "functional privacy",
    "funded_admissible and distinct_successful_credentials in this file",
)
for module in (
    "BoundedScalarsOperation",
    "BoundedScalarsPolicyBridge",
    "BoundedScalarsObservedSoundness",
    "BoundedScalarsIdentity",
):
    examples(
        module,
        "soundness completeness execution check_sound",
        "tests/ArtifactCheckDomains: BoundedScalars bytes; sample_apply_run (5,2,3), observed and actual 0, encode this input, zero hash; BoundedScalarsOperation.completeness supplies assignment and execution",
    )
artifacts = "tests/ArtifactCheckDomains: registry and vault bytes from both successful acceptsBytes checks"
examples("EligibilityRegistryIdentity", "check_sound", artifacts)
examples("EscrowVaultIdentity", "certified", artifacts)
examples(
    "EligibilityRegistryOperation",
    "preservation soundness completeness",
    artifacts
    + "; EligibilityEscrowLinkedFunctional.fixtureContext and fixtureHash, credential 9, beneficiary 7, tag 33, registration (7,33,false); completeness supplies groups",
)
examples(
    "EligibilityEscrowLinkedFunctional",
    "functional funded_witness changed_child_control run_exact progress success_iff preservation replay_refused refusal",
    artifacts
    + "; fixture_scope, funded_witness for success, changed_child_control for refusal",
)
examples(
    "EligibilityEscrowPair",
    "verified_iff funded_iff atomic_pair native_successors",
    artifacts
    + "; use EligibilityEscrowLinkedFunctional.funded_witness with its linked child",
)


examples(
    "EligibilityEscrow",
    "funded_example wrong_credential wrong_registration eligibility_alone_is_insufficient",
    "testContext, (7,33,9), escrow 33 42 0 0; wrong credential 8, wrong registration 34, counterexample escrow 33 0 42 7",
)
examples(
    "EligibilityRegistryRelation",
    "satisfies_iff",
    "constant zero hash, all scalars zero, used=false, groups zero zero false",
)
examples(
    "EscrowVaultGuards",
    "satisfies_iff install_satisfies exists_iff",
    "constant zero hash and base, funded=1, all other inputs zero; install_satisfies supplies assignment",
)


effect_witness = (
    "EffectCallReplay: EffectCallCases.transferOwner.zkir; EffectCalls.context and lawful, "
    "constant zero hash, owned, caller digest 1 and next digest 2, outcome of transfer_owner_accepts"
)
context_witness = (
    "EffectCallReplay: NativeBlockTime.checkTime.zkir; EffectCalls.check_time_before, "
    "scene (some 9) (some 7), scene_lawful, stack with address at 0 and time at 2, constant zero hash"
)
examples(
    "EffectCallExact",
    "iff_source check_applicable to_called to_accepted",
    effect_witness,
)
examples("EffectCallExact", "iff_source_in", context_witness)
examples("EffectCallDecides", "decides", effect_witness)
examples("EffectCallDecides", "decides_in", context_witness)
examples("EffectCalls", "decided", effect_witness)
examples(
    "EffectCalls",
    "log_spend_refuses",
    "EffectCallReplay: StandardEvents.Token.logSpend.zkir, zero hash and empty state and returned lists",
)
examples(
    "BooleanCalls",
    "raise_limit_refuses",
    "EffectCallReplay: EffectCallCases.raiseLimit.zkir; first streams from raise_limit_skips, constant zero hash, empty events and returns",
)


for prefix, artifact in (
    ("bounded_apply", "BoundedScalars.apply"),
    ("counter_advance", "NoctiumExamples.PrivateStateCounter.advance"),
    ("supply_add", "OpenZeppelinPort.PublicSupply.addSupply"),
    ("transcript_apply", "ScalarCellTranscript.apply"),
    ("guarded_round_trip", "GuardedScalarMapAdmission.guardedRoundTrip"),
    ("partial_update", "Issue43GuardedPartialWrites.update"),
    ("bounded_circuit", "boundedRelation"),
):
    examples(
        "ShippedOperations",
        f"{prefix}_exact {prefix}_decides",
        f"scripts/proofs/ShippedOperations.lean: {artifact}.zkir (existing replay case)",
    )


burn_checks = (
    "CallerWitness CounterSetup CurveCircuit DebitWitness EpochWitness FullCircuit NativeBytes "
    "NativeDerivation NativeMemo NativeOpening NativeOwner NativeProgram NativeRecord PrivateTape "
    "Randomizers RecordCircuit"
).split()
for suffix in burn_checks:
    examples(
        "ConfidentialTokenBurnFrom" + suffix,
        "check_sound",
        "OpenZeppelinPort.ConfidentialToken.burnFrom.zkir, fresh default Lean emission, checked on this branch",
    )
examples(
    "ConfidentialTokenBurnProgram",
    "check_sound",
    "OpenZeppelinPort.ConfidentialToken.burn.zkir, fresh default Lean emission",
)
examples(
    "ConfidentialTokenBurnFromImpactBytes",
    "sound",
    "OpenZeppelinPort.ConfidentialToken.burnFrom.impact.json, fresh default Lean emission",
)
for suffix in (
    "NativeMeaning",
    "Relation",
    "NativeCredit",
    "NativeSupply",
    "NativeGuards",
    "NativeSeed",
    "ImpactPlan",
    "NativeReads",
    "Soundness",
):
    examples(
        "ConfidentialTokenMint" + suffix,
        "check_sound checked_layout",
        "OpenZeppelinPort.ConfidentialToken.mint.{zkir,impact.json} from default Lean lowering, decoded MintProgram from MintRelation.check_sound",
    )
examples(
    "ConfidentialTokenMintComparison",
    "check_sound",
    "mintEntry, render the .rangeAndAssertions and .includingComparisons lowerings with their respective plans; comparison passed",
)
examples(
    "ConfidentialTokenMintProcessorTranscript",
    "check_sound",
    "zero assignment, rows=[], activeInputs=[], Result.empty",
)
examples(
    "OpaqueByteWitnessNative",
    "check_sound native_iff fixed raw_substitution_rejected altered_public_rejected",
    "OpaqueByteWitnessReplay over tests/OpaqueByteWitnessCell full emission, decode to expected, zero hash, k=x=0, other=1, bs=[] vs [1], groups from expected operations, returned=[0]",
)
examples(
    "BoundedScalarsABI",
    "accepted_iff",
    WITNESSES["BoundedScalarsOperation", "soundness"],
)
examples(
    "EscrowVaultOperation",
    "preservation",
    artifacts
    + "; locked=funded=1, selector=EscrowVaultSelector.low, frame=.cell (field zero), zero hash, other scalars zero, successor frame one zero zero",
)
for module in ("GuardedWitnessOperation", "GuardedWitnessImpact"):
    examples(
        module,
        "preservation both_branches source_native_iff accepted_iff",
        "tests/ArtifactCheckDomains: GuardedWitness.claim, Field.modulus, constant zero hash, x=old=0, slots 0 false, successor 0 via both_branches",
    )
examples(
    "SDKConstructorConformance",
    "native_iff",
    WITNESSES["SDKInitializerOperation", "soundness"],
)
examples(
    "SDKScalarElaboration",
    "preservation",
    WITNESSES["SDKScalarVerification", "functional"],
)
examples(
    "SDKCallerObservers",
    "native_iff",
    WITNESSES["SDKPairCallerOperation", "soundness"] + "; use the same call twice",
)
examples(
    "SDKReceiptIdentity",
    "accepted_iff published_iff published_identity pinned_recovery_iff recovery_iff changed_snapshot_refused changed_head_invalid",
    "same target, committed status with all flags true, receipt and head at height 1 with identical hashes, pin that receipt, repeat; for changed cases set later height to 2 on snapshot or head respectively",
)
examples(
    "SDKFinality",
    "commit_requires_accepted_observation commit_reply_preserves_finality",
    WITNESSES["SDKReceiptIdentity", "accepted_iff"],
)


examples(
    "ConfidentialTokenMintDeploymentBoundary",
    "check_sound",
    "MintReviewBytes fresh fixture: claimMint and mint ledger output, pinned target profile, caller endpoint [1], mint endpoint [2], reportAuthority of the two presentations, installed lookup from main",
)
examples(
    "SDKScalarHostInputs",
    "native_iff",
    "tests/ArtifactCheckDomains: ScalarWitness; SDKScalarVerification.functional, corresponding encoded invocation, zero hash, values and machine from SDKScalarOperation.completeness",
)


examples(
    "SDKPairRegistration",
    "preservation witness_preservation arguments_preservation gate",
    "SDKPairRegistration.checked passed for TypedWitness.pairProgram, both bindClaim modes",
)
examples(
    "SDKScalarRegistration",
    "preservation gate",
    "SDKScalarRegistration.checked passed for TypedWitness.scalarProgram and bound control",
)
examples(
    "SDKScalarCompilerAgreement",
    "admission checked_iff run_eq run_iff replay_iff",
    "SDKScalarCompilerAgreement.checked and SDKScalarReplay.checked passed; "
    + WITNESSES["SDKScalarVerification", "functional"],
)
examples(
    "SDKScalarGeneral",
    "preservation success_iff refusal_iff",
    "scripts/proofs/SDKScalarGeneral: SDKScalarRecording.ctx, variant .one .one false, Family.relation, (14,7,1,1,1,1,1), old 0; set firstLookup=0 for refusal",
)


examples(
    "PrivateClaimNativePrivacy",
    "privacy different_private_fixture_pair native_observer_equal bound_native_privacy native_progress",
    "different_private_fixture_pair: fixtureValues and secondFixtureValues, zeroHash, host ⟨[],0⟩, constant-zero binding and commitment, empty entries, budget ⟨21,1⟩",
)
token_state = (
    "initialized=true, UInt128 supply 0, empty maps encryptionKeys/balances/pending/memos/"
    "creditEpochs/escrow/escrowSpendEpochs, name/symbol/decimals frozen as .native 0; "
    "ConfidentialTokenMintOracles.example_laws context and zero hash; empty tapes and prior, any final machine. "
    "Premises only, no successful transaction implied"
)
for module, operation in (
    ("Approve", "approve"),
    ("Register", "registerWithKey"),
    ("Transfer", "transfer"),
    ("Move", "_move"),
    ("Sweep", "sweep"),
    ("Burn", "burn"),
    ("BurnFrom", "burnFrom"),
    ("TransferFrom", "transferFrom"),
    ("ClearMemos", "clearMemos"),
):
    examples(
        "ConfidentialToken" + module + "Native",
        "iff_source",
        "default " + operation + " ZKIR and Impact bytes, " + token_state,
    )
for operation in (
    "totalSupply",
    "isRegistered",
    "balanceOf",
    "pendingOf",
    "computeAccountId",
    "allowance",
):
    examples(
        "ConfidentialTokenReadsNative",
        operation,
        "default " + operation + " ZKIR and Impact bytes, " + token_state,
    )
examples(
    "ConfidentialTokenNativeExact",
    "iff_source",
    WITNESSES["ConfidentialTokenApproveNative", "iff_source"],
)
examples(
    "ConfidentialTokenBurnFromExact",
    "iff_source",
    "burnFrom: CurveCircuit.check and ImpactBytes.check, " + token_state,
)
for module in (
    "ConfidentialTokenBurnSoundness",
    "ConfidentialTokenBurnHistorySoundness",
):
    examples(
        module,
        "iff_source",
        "burn: CompleteWitness.check, decoded program by NativeProgram.check_sound, ImpactBytes.check, SourceState.prepare, "
        + token_state,
    )


examples(
    "ConfidentialTokenMintPreservation",
    "mint_preservation source_execution execution",
    "cap_execution with fresh mint ZKIR and Impact bytes checked by MintSoundness, zero hash, testContext, initial (uint128Max - 1), capInputs, memo [11,12,13], epoch 5; source_execution supplies Matched and satisfaction",
)
examples(
    "ConfidentialTokenMintCap",
    "cap_execution",
    WITNESSES["ConfidentialTokenMintPreservation", "mint_preservation"],
)
examples(
    "ConfidentialTokenMintCap",
    "verified_example",
    "MintCap.run on fresh mint emission accepted the cap assignment and 75 groups",
)
examples(
    "ConfidentialTokenMintCallerNative",
    "source_claim_prepared_visible_tuple wrong_target_visible_tuple wrong_selector_visible_tuple wrong_commitment_visible_tuple",
    "prepared_nonvacuous: digest 21; use [] for different target or selector, 0 for different commitment",
)


examples(
    "ConfidentialTokenBurnCoverage",
    "complete",
    "steps=[], indices=[], zero hash, BurnFrom.Exact.blank, MintRunExamples.testContext",
)
for module in (
    "ConfidentialTokenBurnFromNativeSupply",
    "ConfidentialTokenBurnSettlement",
):
    examples(
        module,
        "complete",
        "supply=old=1, cost=1, constant zero hash, key 32 zeros and all coordinates zero",
    )
examples("ConfidentialTokenBurnFromSourceEncoding", "sound", token_state)
examples(
    "ConfidentialTokenBurnImpactBytes",
    "sound",
    "burn.impact.json from the default token emission passed ImpactBytes.check",
)
examples(
    "ConfidentialTokenMintInputCompleteness",
    "complete",
    "MintCap.capInputs and testContext, mint_run_at_cap, MintCompleteness uses bounds, CreditCompleteness.prepare and MintInstall.installed for the witness; default mint bytes",
)
examples(
    "EscrowVaultRelation",
    "sound",
    "EscrowVaultOperation.preservation instantiated at locked=funded=1, selector=EscrowVaultSelector.low, zero hash and other scalars zero supplies the satisfying assignment",
)
examples("EscrowVaultRelation", "checked_sound", artifacts)
examples(
    "SDKPairNativeJoin",
    "complete",
    "both hashes constant zero, digest zero, route 32 zeros, opening and amounts zero, false flag",
)
examples(
    "SDKScalarReplay",
    "complete admitted bound exact_replay realized",
    "SDKScalarReplay.checked passed, admitNativeReplay {} TypedWitness.scalarProgram scalar supplies layout; x=seed=0",
)


def replay_cases():
    replay = Path(__file__).with_name("EffectCallReplay.lean").read_text()
    return {
        operation: filename
        for filename, operation in re.findall(r'\("([\w.]+)", (\w+)\)', replay)
    }


def expand_alias(path, conclusion):
    if not path.stem.startswith("SDK"):
        return conclusion
    for suffix, source, aliases in (
        ("Operation", "Bridge", ("Soundness", "Completeness")),
        ("Verification", "Policy", ("Functional", "Privacy", "Declared")),
        ("Registration", "RegistrationModel", ("Preservation",)),
    ):
        if path.stem.endswith(suffix) and conclusion in aliases:
            file = path.with_name(path.stem.removesuffix(suffix) + source + ".lean")
            match = re.search(
                rf"^def {conclusion} : Prop :=(.*?)(?=^\S|\Z)",
                file.read_text(),
                re.M | re.S,
            )
            if match:
                return f"{conclusion} ({file.stem}): {flat(match[1])}"
    return conclusion


def strip_comments(match):
    text = match[0]
    return text if text.startswith('"') else re.sub(r"[^\n]", " ", text)


def flat(text):
    return " ".join(text.split())


def statement(text):
    depth = 0
    colon = None
    for token in re.finditer(r'"(?:[^"\\]|\\.)*"|:=|:|[(){}\[\]⟨⟩]|\bwhere\b', text):
        part = token[0]
        if part in "({[⟨":
            depth += 1
        elif part in ")}]⟩":
            depth -= 1
        elif depth == 0 and part == ":" and colon is None:
            colon = token.start()
        elif depth == 0 and part in (":=", "where") and colon is not None:
            if re.search(r"\blet\s+[^;\n]*$", text[: token.start()]):
                continue
            return (
                flat(text[:colon]),
                flat(text[colon + 1 : token.start()]),
                flat(text[token.end() :]),
            )
    raise ValueError(text[:160])


def layers(module, name, text):
    if module.startswith("ConfidentialToken") and name in (
        "iff_source",
        "mint_preservation",
        "cap_execution",
    ):
        return "ZKIR check + Impact plan/check + source/evaluator + relation model"
    if module == "PrivateClaimNativePrivacy" and name in (
        "privacy",
        "native_observer_equal",
        "bound_native_privacy",
    ):
        return "source/evaluator + relation model + observer"
    if module == "SDKInitializerRelation" and "checked raw" in text:
        return "Impact initializer check"
    if module == "ConfidentialTokenMintComparison":
        return "ZKIR lowering + Impact rendering + witness binding"
    if module == "ConfidentialTokenMintCallerNative" and name.startswith(
        "production_plan_json"
    ):
        return "Impact rendering"
    if module == "EligibilityRegistryOperation" and "checked plan call" in text:
        return "ZKIR check + Impact plan/check + source/evaluator"
    if module == "EscrowVaultOperation" and "check referencePlan" in text:
        return "ZKIR check + Impact plan/check + relation model"
    if module == "OpaqueByteWitnessNative" and "check f" in text:
        return "ZKIR check + Impact plan/check + relation model"
    if module == "ConfidentialTokenBurnFromImpactBytes" and "check bytes" in text:
        return "Impact plan/check"
    if module == "ConfidentialTokenMintImpactPlan" and "check bytes" in text:
        return "Impact plan/check"
    if module == "ConfidentialTokenMintDeploymentBoundary" and name == "check_sound":
        return "ZKIR check + Impact plan/check + authority model"
    if (
        name == "check_sound"
        and module.startswith("ConfidentialToken")
        and "check bytes" in text
    ):
        return "ZKIR check"
    if module == "ArtifactCheckDomains":
        return "Impact initializer check" if "Initializer" in name else "ZKIR check"
    if module == "SDKInitializerOperation":
        return "Impact initializer check + source/evaluator"
    if module in ("EffectCalls", "BooleanCalls") and "Checked" in text:
        return "checked ZKIR + typed IR + ledger model"
    if (
        module in ("EffectCallExact", "EffectCallDecides", "HelperCalls")
        and "check" in text
        and "circuit" in text
    ):
        return "checked ZKIR + typed IR + ledger model"
    if module == "ShippedOperations" and "bytes" in text:
        return "checked ZKIR + typed IR"
    tags = []
    if re.search(
        r"lowerCircuit|lowerEntrypoint|Zkir\.lower|optimizedInstructions", text
    ):
        tags.append("ZKIR lowering")
    if re.search(r"lowerPlan|Impact\.lower|\.lowerLedger", text):
        tags.append("Impact lowering")
    if re.search(
        r"check zkir impact|checked circuit impact|certifiedBytes|Matches (raw|plan)|ImpactPlan|decodePlan|Impact\.Plan|ImpactExpression",
        text,
    ):
        tags.append("Impact plan/check")
    if re.search(
        r"check zkir impact|checked circuit|certifiedBytes|NativeRelationJson|circuitRows|decodeScalarCall|\.zkir|checked call|checked root",
        text,
    ):
        tags.append("ZKIR check")
    if re.search(r"ArtifactBytes|\bJson\b|\b(check|checked|decode)\b", text):
        tags.append("checker/data")
    if re.search(
        r"CircuitSatisfies|Assignment|\bProgram\b|\.instructions|\.skips|\.returns|NativeState|NativeRelation|\bSatisfies\b",
        text,
    ):
        tags.append("relation model")
    if re.search(
        r"\bExpr\b|\bEntrypoint\b|\.effects|\.inputs|\.circuit|\.constraints|\.entrypoints|\.effectGuards|eraseLocations|\.callInputs|\.outputs",
        text,
    ):
        tags.append("typed IR")
    if re.search(
        r"\.run\b|\.eval\b|runEffect|EvalContext|EvalEnv|LedgerState|FunctionalObligation|PrivacyObligation|SourceOutcome|\bCalled\b",
        text,
    ):
        tags.append("source/evaluator")
    if module == "ByteTotalMigration" and name.startswith(
        ("migrat", "versions_", "prior_total", "next_total")
    ):
        return "source/evaluator"
    if module == "RangeDedupDecision":
        return "ZKIR pass"
    return " + ".join(tags) or "model/helper"


def evidence(module, name, binders, conclusion, context):
    if (module, name) in WITNESSES:
        return WITNESSES[module, name]
    if module in ("EffectCalls", "BooleanCalls"):
        matched = re.fullmatch(r"\(checked : Checked(?:In)? (\w+) bytes\)", binders)
        if matched and (filename := replay_cases().get(matched[1])):
            return f"scripts/proofs/EffectCallReplay.lean: {filename}.zkir with the indicated checker (existing replay case)"
    if module == "ArtifactCheckDomains":
        return "accepted input: corresponding #guard in proofs or tests/ArtifactCheckDomains.lean"
    if context or re.search(
        r"→|∀|\b(?:Functional|Privacy|Completeness|Soundness|Preservation)\w*\b",
        conclusion,
    ):
        return "open"
    if not binders:
        return "no explicit premises"
    simple = re.findall(r"[({][\w\s\'₀-₉]+ : ([^(){}]+)[)}]", binders)
    if (
        len(simple) == binders.count(":")
        and simple
        and all(
            re.fullmatch(
                r"Nat|Nat × Nat|String|(?:_root_\.)?Bool|Scalar|Assignment|Hash|(?:Lean\.)?Json|Fin [1-9]\d*|(?:List|Array|Option) .+|ArtifactBytes.Bytes|EvalEnv|EvalContext|LedgerState|InputStreams|ctx\.modulus = Field\.modulus",
                ty,
            )
            for ty in simple
        )
    ):
        values = [
            "zero, empty string/collection, false, none, null or constant zero by type"
        ]
        if "EvalContext" in simple:
            values.append(
                "Field.modulus, poseidon2 returns .ok 0, other oracles at defaults"
            )
        if "LedgerState" in simple:
            values.append("empty ledger {}")
        if "InputStreams" in simple:
            values.append("streams ⟨[], []⟩")
        return "; ".join(values)
    return "open"


def inventory(path):
    text = COMMENT.sub(strip_comments, path.read_text())
    commands = list(COMMAND.finditer(text))
    contexts = [[]]
    for i, cmd in enumerate(commands):
        kind, name = cmd["kind"], cmd["name"]
        if kind in ("namespace", "section"):
            contexts.append([])
        elif kind == "end":
            if len(contexts) > 1:
                contexts.pop()
        elif kind == "variable":
            contexts[-1].append(
                flat(re.match(r"[^\n]*(?:\n[ \t]+[({\[].*)*", text[cmd.start() :])[0])
            )
        else:
            end = commands[i + 1].start() if i + 1 < len(commands) else len(text)
            binders, conclusion, body = statement(text[cmd.end() : end])
            conclusion = expand_alias(path, conclusion)
            context = " ".join(c for group in contexts for c in group)
            line = text.count("\n", 0, cmd.start()) + 1
            flags = []
            if re.match(r"^(?:by )?(?:with_unfolding_all )?rfl\b", body):
                flags.append("definitional")
            if re.search(
                r"\b(?:check\w*|matches|certifiedBytes)\b[^:]*= (?:Bool\.)?true",
                binders,
                re.I,
            ):
                flags.append("check premise")
            if conclusion in ("True", "False"):
                flags.append("constant conclusion")
            if f": {conclusion})" in binders or f": {conclusion}}}" in binders:
                flags.append("repeated premise")
            yield (
                f"{path}:{line}",
                "private" if cmd["private"] else "public",
                name,
                layers(path.stem, name, binders + " " + conclusion),
                context,
                binders,
                conclusion,
                evidence(path.stem, name, binders, conclusion, context),
                ", ".join(flags),
            )


def omitted_constructors(text):
    source = COMMENT.sub(strip_comments, text)
    for match in re.finditer(
        r"\bnativePlanJson(?:Checked)?\s+[\w.]+\s+`?[\w.]+\s+[\w.]+\.state\s+none\b",
        source,
    ):
        yield source.count("\n", 0, match.start()) + 1


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--lint",
        action="store_true",
        help="reject repeated premises and hardcoded constructor omissions in plan checks",
    )
    args = parser.parse_args()
    if args.lint:
        repeated = [
            row[:3]
            for path in sorted(Path("proofs").glob("*.lean"))
            for row in inventory(path)
            if "repeated premise" in row[-1]
        ]
        for location, _, name in repeated:
            print(f"{location}: {name} repeats a premise")
        omitted = [
            (path, line)
            for path in sorted(Path("proofs").glob("*.lean"))
            for line in omitted_constructors(path.read_text())
        ]
        for path, line in omitted:
            print(
                f"{path}:{line}: check the contract constructor when rendering a plan"
            )
        sys.exit(bool(repeated or omitted))
    writer = csv.writer(sys.stdout, delimiter="\t", lineterminator="\n")
    writer.writerow(
        (
            "location",
            "access",
            "name",
            "visible terms",
            "section context",
            "parameters and hypotheses",
            "proposition",
            "instance or status",
            "review flags",
        )
    )
    for path in sorted(Path("proofs").glob("*.lean")):
        writer.writerows(inventory(path))
