#!/usr/bin/env bash
# Check the fresh SDK inventory and replay each selected operation against its own pins.
set -euo pipefail
umask 077
cd "$(dirname "$0")/../.."
records=false
if [[ $# == 2 && $2 == --check-records ]]; then
  records=true
  set -- "$1"
fi
produce=false
if [[ $# == 2 && $2 == --produce-records ]]; then
  produce=true
  set -- "$1"
fi
if [[ $# -lt 1 || $# -gt 2 || "${2:---first-pass}" != --first-pass || -e "$1" || -L "$1" ]]; then
  echo "usage: $0 NEW_REPORT_DIRECTORY [--first-pass | --produce-records | --check-records]" >&2
  echo "--first-pass goes on after a failed check and lists them all. When none failed, it makes" >&2
  echo "the report that a reviewer signs. It always ends with an error and is no evidence." >&2
  exit 2
fi
source scripts/noctium-dev-env.sh
python3 -B sdk/typescript/test/scalar_review.py ${2:+"$2"}
for name in NOCTIUM_PAIR_WITNESS_PROOF_SRS NOCTIUM_PAIR_CALLER_PROOF_SRS; do
  if [[ ! -f "${!name:-}" ]]; then
    echo "missing input: set $name to the K9 parameter file bls_midnight_2p9" >&2
    exit 2
  fi
done
if [[ $# == 1 && ! -f "${NOCTIUM_SDK_BOUNDARY_REPORT:-}" ]]; then
  echo "missing input: set NOCTIUM_SDK_BOUNDARY_REPORT to the output of scripts/proofs/replay-sdk-boundaries.sh" >&2
  exit 2
fi
python3 -B scripts/evidence_pins.py --sdk
mkdir -p build/experiments
scratch=$(mktemp -d "$PWD/build/experiments/sdk-scalar.XXXXXX")
complete=false
first_pass=false
if [[ $# == 2 ]]; then first_pass=true; fi
finish() {
  if [[ $? == 0 || $complete == true ]]; then
    rm -rf "$scratch"
  else
    echo "The replay stopped. Its reports, rows and new records are in $scratch" >&2
  fi
}
trap finish EXIT
failed="$scratch/failed-checks"
check() {
  if [[ -n ${NOCTIUM_PIN_REVIEW:-} && $1 == python3 && ( ${3:-} =~ ^tests/ || ${4:-} == unittest ) ]]; then
    set -- env -u NOCTIUM_PIN_REVIEW "$@"
  fi
  if [[ $first_pass == false ]]; then
    "$@"
  elif ! "$@"; then
    printf '%q ' "$@" >> "$failed"
    echo >> "$failed"
    echo "The first pass goes on after a failed check: $*" >&2
  fi
}
unset LEAN_PATH LEAN_SRC_PATH
python3 -B scripts/proofs/check-sdk-scalar.py --snapshot "$scratch/sources.json"
python3 -B scripts/proofs/check-sdk-pair.py --snapshot "$scratch/pair-sources.json"
python3 -B scripts/proofs/check-sdk-pair-arguments.py --snapshot "$scratch/pair-arguments-sources.json"
python3 -B scripts/proofs/check-sdk-constructor-inspect.py --snapshot "$scratch/constructor-inspect-sources.json"
python3 -B scripts/proofs/check-sdk-dedicated.py --caller --snapshot "$scratch/caller-sources.json"
python3 -B scripts/proofs/check-sdk-dedicated.py --initializer --snapshot "$scratch/initializer-sources.json"
lake build noctium Noctium.Verification.ImpactDecimal Noctium.Verification.ImpactCallStatement Noctium.Verification.ImpactStatementScalar \
  Noctium.Verification.SourceEffects Noctium.Frontend Noctium.Witness.StageErasure Noctium.Witness.RecordReplay Noctium.Verification.ScalarCircuit Noctium.Verification.ExportAudit Noctium.Verification.GenericStateExportAudit
.lake/build/bin/noctium compile contracts/WitnessSource.lean \
  --target profiles/midnight-ledger-10-zkir-4.0.0-rc.2-target.json \
  --emit ledger --emit witness --emit control --bindings typescript --output "$scratch/first"
bash scripts/proofs/check-sdk-inventory.sh "$scratch" "$scratch/first"
check bash scripts/proofs/replay-sdk-rewrites.sh --from-inventory "$scratch"
bash scripts/proofs/check-sdk-native.sh "$scratch" "$scratch/first"
export NOCTIUM_PAIR_CALLER_STATEMENT_FIXTURE="$scratch/pair-caller-statement.json"
caller_statement_args=("$scratch/first" --fixture "$NOCTIUM_PAIR_CALLER_STATEMENT_FIXTURE")
export NOCTIUM_SCALAR_STATEMENT_FIXTURE="$scratch/scalar-statement.json"
statement_args=("$scratch/first" --fixture "$NOCTIUM_SCALAR_STATEMENT_FIXTURE")
check bash scripts/proofs/check-sdk-pair-runtime.sh "$scratch/first" "$scratch/ctor"
parallel_checks() {
  local job pid status=0
  local -a pids=()
  for job in "$@"; do
    (failed="$scratch/failed-$job"; "$job") &
    pids+=("$!")
  done
  for pid in "${pids[@]}"; do
    wait "$pid" || status=$?
  done
  for job in "$@"; do
    if [[ -f "$scratch/failed-$job" ]]; then
      cat "$scratch/failed-$job" >> "$failed"
    fi
  done
  return "$status"
}
export_sdk_roles() {
  local stem="$1" prefix="$2" policy="Noctium.${1}Verification"
  "$exporter" "proofs.${stem}Policy" -- Noctium.Verification.FunctionalObligation \
    Noctium.Verification.PrivacyObligation "$policy.policy" Noctium.Contract.name Noctium.Entrypoint.name \
    propext Classical.choice Quot.sound > "$scratch/${prefix}model.ndjson"
  "$exporter" "proofs.${stem}Verification" -- "$policy.functional" "$policy.privacy" \
    > "$scratch/${prefix}proofs.ndjson"
  "$exporter" "proofs.${stem}Bridge" -- "$policy.Soundness" "$policy.Completeness" \
    propext Classical.choice Quot.sound > "$scratch/${prefix}native-model.ndjson"
  "$exporter" "proofs.${stem}Operation" -- "$policy.soundness" "$policy.completeness" \
    > "$scratch/${prefix}native-proofs.ndjson"
}
export_dedicated() {
  local stem="$1" prefix="$2" policy="Noctium.${1}Verification" module
  shift 2
  for module in "$@"; do
    lean -D Elab.async=false -D warningAsError=true \
      -o "$scratch/imports/proofs/$stem$module.olean" "proofs/$stem$module.lean"
  done
  "$exporter" "proofs.${stem}Policy" -- "$policy.Functional" "$policy.Privacy" \
    propext Classical.choice Quot.sound > "$scratch/${prefix}model.ndjson"
  "$exporter" "proofs.${stem}Verification" -- "$policy.functional" "$policy.privacy" \
    > "$scratch/${prefix}proofs.ndjson"
  "$exporter" "proofs.${stem}Bridge" -- "$policy.Soundness" "$policy.Completeness" \
    propext Classical.choice Quot.sound > "$scratch/${prefix}native-model.ndjson"
  "$exporter" "proofs.${stem}Operation" -- "$policy.soundness" "$policy.completeness" \
    > "$scratch/${prefix}native-proofs.ndjson"
}
scalar_imports() {
  for module in SDKScalarSource SDKScalarVerification SDKScalarElaboration SDKScalarSourceReconstruction SDKScalarBody SDKScalarRecording SDKScalarReplay SDKScalarGeneral \
    SDKScalarBridge SDKScalarOperation SDKScalarReconstruction SDKScalarStatement SDKScalarObserver SDKScalarControl SDKScalarControlElaboration SDKScalarRefusal SDKScalarElaborationJoin SDKScalarCompilerAgreement SDKScalarRegistrationModel SDKScalarRegistration SDKScalarStatementJoin SDKScalarABI SDKScalarHostInputs \
    SDKJournal SDKRecovery SDKRecoveryRead SDKRecoveryCallbacks SDKFinality; do
    lean -D Elab.async=false -D warningAsError=true \
      -o "$scratch/imports/proofs/$module.olean" "proofs/$module.lean"
  done
}
pair_imports() {
  for module in SDKPairWitnessPolicy SDKPairWitnessVerification SDKPairWitnessElaboration SDKPairWitnessControl \
    SDKPairWitnessRelation SDKPairWitnessImpact SDKPairWitnessBridge SDKPairWitnessOperation SDKPairWitnessReconstruction; do
    lean -D Elab.async=false -D warningAsError=true \
      -o "$scratch/imports/proofs/$module.olean" "proofs/$module.lean"
  done
  for module in SDKPairArgumentsPolicy SDKPairArgumentsVerification SDKPairArgumentsRelation \
    SDKPairArgumentsImpact SDKPairArgumentsBridge SDKPairArgumentsOperation SDKPairArgumentsReconstruction \
    SDKPairComposition SDKPairObservers; do
    lean -D Elab.async=false -D warningAsError=true \
      -o "$scratch/imports/proofs/$module.olean" "proofs/$module.lean"
  done
}
constructor_imports() {
  for module in StoredOperands SDKConstructorInspect{Policy,Verification,Relation,Impact,Bridge,Operation,Reconstruction} SDKInitializerRelation; do
    lean -D Elab.async=false -D warningAsError=true \
      -o "$scratch/imports/proofs/$module.olean" "proofs/$module.lean"
  done
}
scalar() {
  for module in SDKScalarFinality SDKScalarContinuation SDKScalarStagedRefusal SDKScalarAssertionRecording SDKScalarTape SDKScalarIndependentReplies SDKScalarPendingLookup SDKPersistence SDKCommitRecovery SDKCompetingAttempts SDKRetryObserver \
    SDKReceiptIdentity SDKDeploymentReceipt SDKReceiptStart SDKPersistenceDriver SDKPersistenceObserver SDKTransactionSurface SDKPendingProgress SDKDelayedAcceptance SDKScalarSecondRecovery; do
    lean -D Elab.async=false -D warningAsError=true \
      -o "$scratch/imports/proofs/$module.olean" "proofs/$module.lean"
  done
  check lean -D Elab.async=false -D warningAsError=true --run scripts/proofs/SDKScalarElaboration.lean
  check lean -D Elab.async=false -D warningAsError=true --run scripts/proofs/SDKScalarRecording.lean
  check lean -D Elab.async=false -D warningAsError=true --run scripts/proofs/SDKScalarReplay.lean
  check lean -D Elab.async=false -D warningAsError=true --run scripts/proofs/SDKScalarRefusal.lean "$scratch/first"
  check lean -D Elab.async=false -D warningAsError=true --run scripts/proofs/SDKScalarElaborationJoin.lean "$scratch/first"
  check lean -D Elab.async=false -D warningAsError=true --run scripts/proofs/SDKScalarCompilerAgreement.lean
  check lean -D Elab.async=false -D warningAsError=true --run scripts/proofs/SDKScalarControlElaboration.lean "$scratch/first"
  check cmp "$scratch/first/TypedWitness.ScalarWitness.claim.witness.control.json" \
    runtime/tests/fixtures/witness/321/TypedWitness.ScalarWitness.claim.witness.control.json
  check lean -D Elab.async=false -D warningAsError=true --run scripts/proofs/SDKScalarControl.lean "$scratch/first"
  check lean -D Elab.async=false -D warningAsError=true --run scripts/proofs/SDKScalarABI.lean "$scratch/first"
  check lean -D Elab.async=false -D warningAsError=true --run scripts/proofs/SDKScalarFinality.lean "$scratch/first"
  check lean -D Elab.async=false -D warningAsError=true --run scripts/proofs/SDKScalarContinuation.lean "$scratch/first"
  check lean -D Elab.async=false -D warningAsError=true --run scripts/proofs/SDKScalarStagedRefusal.lean "$scratch/first"
  check lean -D Elab.async=false -D warningAsError=true --run scripts/proofs/SDKCommitRecovery.lean "$scratch/first"
  check lean -D Elab.async=false -D warningAsError=true --run scripts/proofs/SDKCompetingAttempts.lean
  check lean -D Elab.async=false -D warningAsError=true --run scripts/proofs/SDKDelayedAcceptance.lean
  check lean -D Elab.async=false -D warningAsError=true --run scripts/proofs/SDKScalarSecondRecovery.lean "$scratch/first"
  check lean -D Elab.async=false -D warningAsError=true --run scripts/proofs/SDKReceiptIdentity.lean
  check lean -D Elab.async=false -D warningAsError=true --run scripts/proofs/SDKDeploymentReceipt.lean
  check lean -D Elab.async=false -D warningAsError=true --run scripts/proofs/SDKReceiptStart.lean
  check lean -D Elab.async=false -D warningAsError=true --run scripts/proofs/SDKScalarReconstruction.lean "$scratch/first"
  check lean -D Elab.async=false -D warningAsError=true --run scripts/proofs/SDKScalarStatement.lean "${statement_args[@]}"
  check lean -D Elab.async=false -D warningAsError=true --run scripts/proofs/SDKScalarStatementJoin.lean "${statement_args[@]}"
  mkdir "$scratch/scalar-staged-refusal"
  lean -DElab.async=false -DwarningAsError=true scripts/proofs/SDKScalarStagedRefusalEvidence.lean \
    > "$scratch/scalar-staged-refusal/report.json"
  check python3 -B scripts/proofs/check-sdk-scalar-staged-refusal.py "$scratch/scalar-staged-refusal" "$exporter"
  mkdir "$scratch/scalar-pending-lookup"
  lean -DElab.async=false -DwarningAsError=true --run scripts/proofs/SDKScalarPendingLookup.lean --report \
    > "$scratch/scalar-pending-lookup/report.json"
  check python3 -B scripts/proofs/check-sdk-scalar-pending-lookup.py "$scratch/scalar-pending-lookup" "$exporter" "$scratch/first"
  mkdir "$scratch/scalar-compiler-agreement"
  lean -DElab.async=false -DwarningAsError=true scripts/proofs/SDKScalarCompilerAgreementEvidence.lean \
    > "$scratch/scalar-compiler-agreement/report.json"
  check python3 -B scripts/proofs/check-sdk-scalar-compiler-agreement.py "$scratch/scalar-compiler-agreement" "$exporter"
  mkdir "$scratch/scalar-source-reconstruction"
  lean -DElab.async=false -DwarningAsError=true scripts/proofs/SDKScalarSourceReconstruction.lean \
    > "$scratch/scalar-source-reconstruction/report.json"
  check python3 -B scripts/proofs/check-sdk-scalar-source-reconstruction.py "$scratch/scalar-source-reconstruction" "$exporter"
  mkdir "$scratch/scalar-body"
  lean -DElab.async=false -DwarningAsError=true scripts/proofs/SDKScalarBody.lean \
    > "$scratch/scalar-body/report.json"
  check python3 -B scripts/proofs/check-sdk-scalar-body.py "$scratch/scalar-body" "$exporter"
  mkdir "$scratch/scalar-registration"
  if $produce || $first_pass; then
    check python3 -B scripts/proofs/check-sdk-scalar-registration.py "$scratch/scalar-registration" "$scratch/first" "$exporter" --produce
  else
    check python3 -B scripts/proofs/check-sdk-scalar-registration.py "$scratch/scalar-registration" "$scratch/first" "$exporter"
  fi
  if ! $first_pass && ! $produce; then
    check python3 -B tests/check-sdk-scalar-registration.py "$scratch/first"
  fi
  check python3 -B tests/check-sdk-scalar-registration-audit.py
  mkdir "$scratch/scalar-general"
  lean -DElab.async=false -DwarningAsError=true scripts/proofs/SDKScalarGeneral.lean \
    > "$scratch/scalar-general/report.json"
  check python3 -B scripts/proofs/check-sdk-scalar-general.py "$scratch/scalar-general" "$exporter"
  mkdir "$scratch/scalar-host-inputs"
  lean -DElab.async=false -DwarningAsError=true scripts/proofs/SDKScalarHostInputs.lean \
    > "$scratch/scalar-host-inputs/report.json"
  check python3 -B scripts/proofs/check-sdk-scalar-host-inputs.py "$scratch/scalar-host-inputs" "$exporter"
  mkdir "$scratch/scalar-conformance"
  lean -DElab.async=false -DwarningAsError=true -o "$scratch/imports/proofs/SDKScalarConformance.olean" \
    proofs/SDKScalarConformance.lean > "$scratch/scalar-conformance/report.json"
  lean -DElab.async=false -DwarningAsError=true --run scripts/proofs/SDKScalarFrames.lean \
    > "$scratch/scalar-conformance/lean.jsonl"
  bash scripts/proofs/build-sdk-scalar-client.sh "$scratch"
  check python3 -B scripts/proofs/check-sdk-scalar-readback.py "$scratch" "$exporter" --runtime
  mkdir "$scratch/scalar-tape"
  lean -DElab.async=false -DwarningAsError=true scripts/proofs/SDKScalarTape.lean > "$scratch/scalar-tape/report.json"
  check python3 -B scripts/proofs/check-sdk-scalar-tape.py "$scratch/scalar-tape" "$exporter" "$scratch/first"
  mkdir "$scratch/scalar-independent-replies"
  lean -DElab.async=false -DwarningAsError=true scripts/proofs/SDKScalarIndependentReplies.lean > "$scratch/scalar-independent-replies/report.json"
  check python3 -B scripts/proofs/check-sdk-scalar-independent-replies.py "$scratch/scalar-independent-replies" "$exporter" "$scratch/first"
  check bash scripts/proofs/check-sdk-scalar-matrix.sh "$scratch/first" "$scratch/callbacks.tsv"
  lean -DElab.async=false -DwarningAsError=true -o "$scratch/imports/proofs/SDKScalarSuccessfulReplay.olean" \
    proofs/SDKScalarSuccessfulReplay.lean
  lean -DElab.async=false -DwarningAsError=true scripts/proofs/SDKScalarSuccessfulReplay.lean \
    > "$scratch/scalar-independent-replies/success.json"
  "$exporter" proofs.SDKScalarSuccessfulReplay -- Noctium.SDKScalarSuccessfulReplay.frozen_replay_iff \
    propext Classical.choice Quot.sound > "$scratch/scalar-independent-replies/success.ndjson"
  lake env leanchecker --from-export "$scratch/scalar-independent-replies/success.ndjson"
  export_sdk_roles SDKScalar ""
  check bash tests/check-sdk-scalar-privacy-vacuity.sh "$scratch"
}
pair_witness() {
  export_sdk_roles SDKPairWitness pair-
  check lean -D Elab.async=false -D warningAsError=true --run scripts/proofs/SDKPairWitnessVerification.lean "$scratch/first"
  check lean -D Elab.async=false -D warningAsError=true --run scripts/proofs/SDKPairWitnessElaboration.lean
  check lean -D Elab.async=false -D warningAsError=true --run scripts/proofs/SDKPairWitnessOperation.lean "$scratch/first"
  check lean -D Elab.async=false -D warningAsError=true --run scripts/proofs/SDKPairWitnessReconstruction.lean "$scratch/first"
}
pair_arguments() {
  mkdir "$scratch/pair-elaboration"
  lean -DElab.async=false -DwarningAsError=true -o "$scratch/imports/proofs/SDKPairArgumentsElaboration.olean" \
    proofs/SDKPairArgumentsElaboration.lean
  lean -DElab.async=false -DwarningAsError=true -o "$scratch/imports/proofs/SDKPairArgumentsFrame.olean" \
    proofs/SDKPairArgumentsFrame.lean > "$scratch/pair-elaboration/report.json"
  check python3 -B scripts/proofs/check-sdk-pair-elaboration.py "$scratch/pair-elaboration" "$exporter"
  check lean -DElab.async=false -DwarningAsError=true --run scripts/proofs/SDKPairArgumentsElaborationControls.lean
  export_sdk_roles SDKPairArguments pair-arguments-
  for driver in Verification Operation Reconstruction; do
    check lean -D Elab.async=false -D warningAsError=true --run "scripts/proofs/SDKPairArguments$driver.lean" "$scratch/first"
  done
  for driver in SDKPairComposition SDKPairObservers; do
    check lean -D Elab.async=false -D warningAsError=true --run "scripts/proofs/$driver.lean" "$scratch/first"
  done
}
pair_caller() {
  export_dedicated SDKPairCaller caller- Policy Verification Relation Impact Bridge Operation Reconstruction
  lean -D Elab.async=false -D warningAsError=true \
    -o "$scratch/imports/proofs/SDKCallerObservers.olean" proofs/SDKCallerObservers.lean
  for driver in SDKPairCallerVerification SDKPairCallerOperation SDKCallerObservers; do
    check lean -D Elab.async=false -D warningAsError=true --run "scripts/proofs/$driver.lean" "$scratch/first"
  done
  check lean -D Elab.async=false -D warningAsError=true --run scripts/proofs/SDKPairCallerReconstruction.lean "${caller_statement_args[@]}"
}
initializer() {
  export_dedicated SDKInitializer initializer- Policy Verification Bridge Operation
  mkdir "$scratch/initializer-elaboration"
  lean -DElab.async=false -DwarningAsError=true -o "$scratch/imports/proofs/SDKInitializerElaboration.olean" \
    proofs/SDKInitializerElaboration.lean > "$scratch/initializer-elaboration/report.json"
  check python3 -B scripts/proofs/check-sdk-initializer-elaboration.py "$scratch/initializer-elaboration" "$exporter"
  mkdir "$scratch/constructor-source"
  lean -DElab.async=false -DwarningAsError=true -o "$scratch/imports/proofs/SDKConstructorSource.olean" \
    proofs/SDKConstructorSource.lean > "$scratch/constructor-source/report.json"
  lean -DElab.async=false -DwarningAsError=true scripts/proofs/SDKConstructorSource.lean
  check python3 -B scripts/proofs/check-sdk-constructor-source.py "$scratch/constructor-source" "$exporter"
  for driver in SDKInitializerVerification SDKInitializerOperation; do
    check lean -D Elab.async=false -D warningAsError=true --run "scripts/proofs/$driver.lean" "$scratch/ctor"
  done
  mkdir "$scratch/initializer-abi"
  lean -DElab.async=false -DwarningAsError=true -o "$scratch/imports/proofs/SDKInitializerABI.olean" \
    proofs/SDKInitializerABI.lean > "$scratch/initializer-abi/report.json"
  local_initializer_plan="$scratch/ctor/ConstructorPreflight.inspect.impact.json"
  lean -DElab.async=false -DwarningAsError=true --run scripts/proofs/SDKInitializerABI.lean \
    "$local_initializer_plan" > "$scratch/initializer-abi/lean.jsonl"
  check python3 -B scripts/proofs/check-sdk-initializer-abi.py "$scratch/initializer-abi" "$exporter" "$local_initializer_plan"
  check python3 -B tests/check-sdk-initializer-abi.py
}
inspect_constructor() {
  export_sdk_roles SDKConstructorInspect constructor-inspect-
  for driver in Verification Operation Reconstruction; do
    check lean -D Elab.async=false -D warningAsError=true --run "scripts/proofs/SDKConstructorInspect$driver.lean" "$scratch/ctor"
  done
  inspect="$scratch/inspect-abi"
  mkdir "$inspect"
  lean -DElab.async=false -DwarningAsError=true -o "$scratch/imports/proofs/SDKInspectABI.olean" \
    proofs/SDKInspectABI.lean > "$inspect/report.json"
  lean -DElab.async=false -DwarningAsError=true --run scripts/proofs/SDKInspectABI.lean > "$inspect/lean.jsonl"
  check python3 -B scripts/proofs/check-sdk-inspect-abi.py "$inspect" "$exporter" "$scratch/ctor"
  check python3 -B tests/test_check_sdk_inspect_frames.py
}
constructor_checks() {
  parallel_checks initializer inspect_constructor
  check bash scripts/proofs/check-sdk-inspect-runtime.sh "$scratch"
  mkdir "$scratch/constructor-conformance"
  lean -DElab.async=false -DwarningAsError=true -o "$scratch/imports/proofs/SDKConstructorConformance.olean" \
    proofs/SDKConstructorConformance.lean > "$scratch/constructor-conformance/report.json"
  conformance_args=("$scratch" "$exporter" --runtime)
  check python3 -B scripts/proofs/check-sdk-constructor-conformance.py "${conformance_args[@]}"
  mkdir "$scratch/inspect-conformance"
  lean -DElab.async=false -DwarningAsError=true -o "$scratch/imports/proofs/SDKInspectConformance.olean" \
    proofs/SDKInspectConformance.lean > "$scratch/inspect-conformance/report.json"
  check python3 -B scripts/proofs/check-sdk-inspect-readback.py "${conformance_args[@]}"
  check bash scripts/proofs/check-sdk-initializer-deployment.sh "$scratch" "$NOCTIUM_PAIR_WITNESS_PROOF_SRS" --exhaustive
  mkdir "$scratch/initializer-inspection"
  lean -DElab.async=false -DwarningAsError=true -o "$scratch/imports/proofs/SDKInitializerInspection.olean" \
    proofs/SDKInitializerInspection.lean > "$scratch/initializer-inspection/report.json"
  check python3 -B scripts/proofs/check-sdk-initializer-inspection.py "$scratch/initializer-inspection" "$exporter"
  lean -DElab.async=false -DwarningAsError=true --run scripts/proofs/SDKInspectionHistory.lean \
    > "$scratch/initializer-inspection/requests.json"
  inspection_histories() {
    NOCTIUM_CONSTRUCTOR_PREFLIGHT_DIR="$scratch/ctor" \
      NOCTIUM_INSPECTION_HISTORY="$scratch/initializer-inspection/requests.json" \
      cargo +1.100.0 test --offline --locked --manifest-path runtime/Cargo.toml \
        --test constructor_preflight \
        -- --ignored --exact --color never --format pretty inspection_matches_lean_histories \
        | tee "$scratch/initializer-inspection/runtime.log" &&
      grep -Fxq 'test inspection_matches_lean_histories ... ok' "$scratch/initializer-inspection/runtime.log"
  }
  check inspection_histories
}
pair_checks() {
  parallel_checks pair_witness pair_arguments pair_caller
  lean -DElab.async=false -DwarningAsError=true -o "$scratch/imports/proofs/SDKPairNativeJoin.olean" proofs/SDKPairNativeJoin.lean
  check lean -DElab.async=false -DwarningAsError=true --run scripts/proofs/SDKPairNativeJoin.lean "$scratch/first"
  mkdir "$scratch/pair-linked"
  lean -DElab.async=false -DwarningAsError=true -o "$scratch/imports/proofs/SDKPairLinkedFrame.olean" \
    proofs/SDKPairLinkedFrame.lean > "$scratch/pair-linked/report.json"
  check lean -DElab.async=false -DwarningAsError=true --run scripts/proofs/SDKPairLinkedFrameControls.lean
  check python3 -B scripts/proofs/check-sdk-pair-linked.py "$scratch/pair-linked" "$exporter"
  mkdir "$scratch/pair-abi"
  lean -DElab.async=false -DwarningAsError=true -o "$scratch/imports/proofs/SDKPairABI.olean" \
    proofs/SDKPairABI.lean > "$scratch/pair-abi/report.json"
  lean -DElab.async=false -DwarningAsError=true --run scripts/proofs/SDKPairABI.lean > "$scratch/pair-abi/lean.jsonl"
  check bash sdk/typescript/test/pair-abi.sh "$scratch/first" "$scratch/pair-abi/lean.jsonl"
  mkdir "$scratch/pair-provider"
  lean -DElab.async=false -DwarningAsError=true -o "$scratch/imports/proofs/SDKPairProvider.olean" \
    proofs/SDKPairProvider.lean
  lean -DElab.async=false -DwarningAsError=true -o "$scratch/imports/proofs/SDKPairPending.olean" \
    proofs/SDKPairPending.lean > "$scratch/pair-provider/report.json"
  lean -DElab.async=false -DwarningAsError=true --run scripts/proofs/SDKPairPending.lean \
    > "$scratch/pair-provider/pending.jsonl"
  lean -DElab.async=false -DwarningAsError=true -o "$scratch/imports/proofs/SDKPairCalleeFinality.olean" proofs/SDKPairCalleeFinality.lean
  check lean -DElab.async=false -DwarningAsError=true --run scripts/proofs/SDKPairCalleeFinality.lean
  "$exporter" proofs.SDKPairCalleeFinality -- \
    Noctium.SDKPairCalleeFinality.{freeze_iff,refused,mismatch_refused,applied_iff,commit_once} \
    propext Classical.choice Quot.sound > "$scratch/pair-provider/callee-finality.ndjson"
  lake env leanchecker --from-export "$scratch/pair-provider/callee-finality.ndjson"
  check lean -DElab.async=false -DwarningAsError=true --run scripts/proofs/SDKPairProviderControls.lean
  check lean -DElab.async=false -DwarningAsError=true --run scripts/proofs/SDKPairWitnessControl.lean "$scratch/first"
  lean -DElab.async=false -DwarningAsError=true --run scripts/proofs/SDKPairWitnessControl.lean --vectors \
    > "$scratch/pair-provider/observed.jsonl"
  pair_callbacks() {
    NOCTIUM_PAIR_PENDING_VECTORS="$scratch/pair-provider/pending.jsonl" \
    NOCTIUM_PAIR_PROVIDER_VECTORS="$scratch/pair-provider/observed.jsonl" \
    NOCTIUM_AGGREGATE_ARGUMENT_ARTIFACTS="$scratch/first" NOCTIUM_PAIR_ABI_VECTORS="$scratch/pair-abi/lean.jsonl" \
      cargo +1.100.0 test --offline --locked --manifest-path runtime/Cargo.toml \
        --test pair_callback_identity \
        -- --ignored --exact --color never --format pretty emitted_pair_controls_forward_lean_requests emitted_pair_pending_responses \
        | tee "$scratch/pair-abi/runtime.log" &&
      grep -Fxq 'test emitted_pair_controls_forward_lean_requests ... ok' "$scratch/pair-abi/runtime.log" &&
      grep -Fxq 'test emitted_pair_pending_responses ... ok' "$scratch/pair-abi/runtime.log"
  }
  check pair_callbacks
  check python3 -B scripts/proofs/check-sdk-pair-abi.py "$scratch/pair-abi" "$exporter"
  check python3 -B scripts/proofs/check-sdk-pair-provider.py "$scratch/pair-provider" "$exporter"
  pair_dir="$scratch/pair-conformance"
  mkdir -p "$pair_dir/witness" "$pair_dir/arguments"
  for pair_kind in Witness Arguments; do
    pair_module="SDKPair${pair_kind}Conformance"
    if [[ $pair_kind == Witness ]]; then pair_tag=witness; else pair_tag=arguments; fi
    lean -DElab.async=false -DwarningAsError=true -o "$scratch/imports/proofs/$pair_module.olean" \
      "proofs/$pair_module.lean" > "$pair_dir/$pair_tag/report.json"
  done
  lean -DElab.async=false -DwarningAsError=true --run scripts/proofs/SDKPairFrames.lean > "$pair_dir/lean.jsonl"
  bash scripts/proofs/build-sdk-pair-client.sh "$scratch/first" "$pair_dir/client"
  check python3 -B scripts/proofs/check-sdk-pair-readback.py "$scratch" "$exporter" --runtime
  mkdir "$scratch/caller-conformance"
  lean -DElab.async=false -DwarningAsError=true -o "$scratch/imports/proofs/SDKPairCallerConformance.olean" \
    proofs/SDKPairCallerConformance.lean > "$scratch/caller-conformance/report.json"
  lean -DElab.async=false -DwarningAsError=true --run scripts/proofs/SDKCallerFrames.lean \
    > "$scratch/caller-conformance/lean.jsonl"
  bash scripts/proofs/build-sdk-caller-client.sh "$scratch/first" "$scratch/caller-conformance/client"
  check python3 -B scripts/proofs/check-sdk-caller-readback.py "$scratch" "$exporter" --runtime
}
(
  export LEAN_PATH
  LEAN_PATH="$scratch/imports:$(lake env printenv LEAN_PATH)"
  exporter=$(lake env which leanexport)
  lean -D Elab.async=false -D warningAsError=true \
    -o "$scratch/imports/proofs/SDKScalarPolicy.olean" proofs/SDKScalarPolicy.lean
  parallel_checks scalar_imports pair_imports constructor_imports
  parallel_checks scalar constructor_checks pair_checks
  if $first_pass; then
    check python3 -B scripts/proofs/check-named-sdk-readbacks.py "$scratch/readbacks" --first-pass
  elif ! $produce; then
    check python3 -B scripts/proofs/check-named-sdk-readbacks.py "$scratch/readbacks"
    check env -u LEAN_PATH -u NOCTIUM_PIN_REVIEW python3 -B -m unittest tests.test_sdk_scalar_readback tests.test_sdk_constructor_conformance \
      tests.test_sdk_inspect_readback tests.test_sdk_pair_readback tests.test_sdk_caller_readback
  fi
  check python3 -B scripts/proofs/check-sdk-source-agreement.py "$scratch" "$exporter"
  mkdir "$scratch/pair-registration"
  if $produce || $first_pass; then
    check python3 -B scripts/proofs/check-sdk-pair-registration.py "$scratch/pair-registration" "$scratch/first" "$exporter" --produce
  else
    check python3 -B scripts/proofs/check-sdk-pair-registration.py "$scratch/pair-registration" "$scratch/first" "$exporter"
  fi
  if $produce; then
    python3 -B scripts/proofs/write-sdk-readbacks.py "$scratch" --stage "$1"
    exit 0
  fi
  if $first_pass; then
    check python3 -B scripts/proofs/write-sdk-readbacks.py "$scratch" --first-pass
    echo "tests.test_sdk_registration_receipt.CommittedReceipt waits for R6-records"
  else
    check env -u LEAN_PATH -u NOCTIUM_PIN_REVIEW python3 -B -m unittest tests.test_sdk_pair_registration
  fi
  if $first_pass || $records; then
    check env -u LEAN_PATH -u NOCTIUM_PIN_REVIEW python3 -B -m unittest tests.test_sdk_pair_finality tests.test_sdk_pair_composition.ComposedReceipt tests.test_sdk_pair_witness_call.PairWitnessCallTest tests.test_sdk_finality_roles tests.test_sdk_scalar_deployed_identity
    echo "R8 judges tests.test_sdk_finalized_identity after R9d-Initializer, tests.test_sdk_pair_composition.RetainedRecovery and tests.test_sdk_pair_witness_call.RetainedWitnessCall after R9d-Pairs."
    echo "R8 judges finality, pair identities, gates, operation and registration coverage tests and the scalar edition after R6-i4."
  else
    check env -u LEAN_PATH -u NOCTIUM_PIN_REVIEW python3 -B -m unittest tests.test_sdk_pair_finality tests.test_sdk_pair_composition tests.test_sdk_pair_witness_call tests.test_sdk_finality_roles tests.test_sdk_finalized_identity tests.test_sdk_scalar_deployed_identity
  fi
  if $first_pass; then
    check env -u LEAN_PATH -u NOCTIUM_PIN_REVIEW python3 -B -m unittest tests.test_sdk_source_agreement tests.test_sdk_registration_receipt.RegistrationReceiptTest tests.test_sdk_elaboration_roles
  else
    check env -u LEAN_PATH -u NOCTIUM_PIN_REVIEW python3 -B -m unittest tests.test_sdk_source_agreement tests.test_sdk_registration_receipt tests.test_sdk_elaboration_roles
  fi
  mkdir "$scratch/supplement"
  lean -DElab.async=false -DwarningAsError=true --run scripts/proofs/SDKRecoveryRead.lean > "$scratch/supplement/read.tsv"
  lean -DElab.async=false -DwarningAsError=true --run scripts/proofs/SDKRecoveryCallbacks.lean > "$scratch/supplement/callbacks.tsv"
  lean -DElab.async=false -DwarningAsError=true --run scripts/proofs/SDKPendingProgress.lean > "$scratch/supplement/pending.tsv"
  lean -DElab.async=false -DwarningAsError=true --run scripts/proofs/SDKTransactionSurface.lean > "$scratch/supplement/driver.tsv"
  lean -DElab.async=false -DwarningAsError=true -o "$scratch/imports/SDKSupplementEvidence.olean" \
    scripts/proofs/SDKSupplementEvidence.lean > "$scratch/supplement/report.json"
  check python3 -B scripts/proofs/check-sdk-supplement.py "$scratch/supplement" "$exporter"
  check cmp "$scratch/supplement/report.json" docs/development/sdk-supplement.json
  check bash sdk/typescript/test/recovery-read.sh "$scratch/supplement/read.tsv"
  check bash sdk/typescript/test/recovery-callbacks.sh "$scratch/supplement/callbacks.tsv"
  check bash sdk/typescript/test/pending-progress.sh "$scratch/supplement/pending.tsv"
  check bash sdk/typescript/test/transaction-surface.sh "$scratch/supplement/driver.tsv"
)
if $produce; then exit 0; fi
scalar_kernel() { check python3 -B scripts/proofs/check-sdk-scalar.py "$scratch" "$scratch/scalar-report"; }
witness_kernel() { check python3 -B scripts/proofs/check-sdk-pair.py "$scratch" "$scratch/pair-report"; }
arguments_kernel() { check python3 -B scripts/proofs/check-sdk-pair-arguments.py "$scratch" "$scratch/arguments-report"; }
inspect_kernel() { check python3 -B scripts/proofs/check-sdk-constructor-inspect.py "$scratch" "$scratch/inspect-report"; }
caller_kernel() { check python3 -B scripts/proofs/check-sdk-dedicated.py --caller "$scratch" "$scratch/caller-report"; }
initializer_kernel() { check python3 -B scripts/proofs/check-sdk-dedicated.py --initializer "$scratch" "$scratch/initializer-report"; }
parallel_checks scalar_kernel witness_kernel arguments_kernel inspect_kernel caller_kernel initializer_kernel
if [[ -e $failed ]]; then
  echo "The first pass is no evidence. These checks failed:" >&2
  cat "$failed" >&2
  exit 1
fi
mv "$scratch/caller-report" "$scratch/scalar-report/pair-caller"
mv "$scratch/initializer-report" "$scratch/scalar-report/initializer"
mv "$scratch/pair-report" "$scratch/scalar-report/pair-witness"
mv "$scratch/arguments-report" "$scratch/scalar-report/pair-arguments"
mv "$scratch/inspect-report" "$scratch/scalar-report/constructor-inspect"
cp "$scratch/callbacks.tsv" "$scratch/scalar-report/sdk-scalar-matrix.tsv"
cp "$scratch/sdk-registry.json" "$scratch/scalar-report/sdk-registry.json"
cp "$scratch/pair-registration/replay.json" "$scratch/scalar-report/sdk-pair-registration-replay.json"
cp "$scratch/scalar-registration/replay.json" "$scratch/scalar-report/sdk-scalar-registration-replay.json"
cp "$scratch"/readbacks/sdk-*-readback.json "$scratch/scalar-report/"
cp "$scratch/initializer-deployment/corpus.json" "$scratch/scalar-report/sdk-deployment-corpus.json"
cp "$scratch/initializer-deployment/report.json" "$scratch/scalar-report/sdk-initializer-deployment.json"
# Check the same compiler files again after all proofs and runtime tests, before publication.
coverage=()
if $first_pass; then
  echo "R6-i judges retained scalar and pair registrations, tests/check-sdk-scalar-registration.py, check-named-sdk-readbacks.py, tests.test_sdk_pair_registration and check-scalar-profile.py."
  echo "R6-i judges tests.test_sdk_scalar_readback, tests.test_sdk_constructor_conformance, tests.test_sdk_inspect_readback, tests.test_sdk_pair_readback and tests.test_sdk_caller_readback."
  echo "R6-i judges conformance traces, source agreement and registration coverage against the renewed records."
  coverage+=(--source-only)
elif $records; then
  coverage+=(--records-only)
fi
python3 -B scripts/proofs/sdk-operation-coverage.py "$scratch/scalar-report" "${coverage[@]}" \
  --inventory "$scratch" --policy sdk-development-v1 > /dev/null
mkdir "$1"
cp -R "$scratch/scalar-report/." "$1/"
if [[ $# == 1 ]]; then
  python3 -B sdk/typescript/test/check-scalar-profile.py "$1"
fi
cp "$scratch/supplement/report.json" "$1/sdk-supplement.json"
python3 -B sdk/typescript/test/check-scalar-profile-mutations.py "$1/proof-profile.json"
if [[ $# == 2 ]]; then
  complete=true
  python3 -B sdk/typescript/test/check-scalar-profile.py "$1" --first-pass "$scratch/first"
  echo "the first pass did not end with an error" >&2
  exit 1
fi
if $records; then exit 0; fi
env -u NOCTIUM_PIN_REVIEW python3 -B tests/check-sdk-operation-coverage.py "$1" "$scratch"
env -u NOCTIUM_PIN_REVIEW python3 -B tests/check-sdk-registration-coverage.py "$1"
cp "$NOCTIUM_SCALAR_STATEMENT_FIXTURE" "$1/sdk-scalar-statement.json"
edition_args=("$1" "$scratch/first" "$NOCTIUM_SDK_BOUNDARY_REPORT" "$NOCTIUM_SCALAR_STATEMENT_FIXTURE")
if [[ -n "${NOCTIUM_SCALAR_EDITION:-}" ]]; then
  python3 -B scripts/proofs/check-sdk-scalar-edition.py --write "$NOCTIUM_SCALAR_EDITION" "${edition_args[@]}"
else
  env -u NOCTIUM_PIN_REVIEW python3 -B tests/check-sdk-scalar-edition.py "${edition_args[@]}"
fi
