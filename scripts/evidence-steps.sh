#!/usr/bin/env bash
set -eo pipefail
umask 077
step=$1
work=$2
helpers=$3
shift 3
unset CARGO_TARGET_DIR NOCTIUM_DEFAULT_CARGO_TARGET
source scripts/noctium-dev-env.sh
set -u
P=scripts/proofs
T=sdk/typescript/test
D=docs/development
target=profiles/midnight-ledger-10-zkir-4.0.0-rc.2-target.json
compiler=.lake/build/bin/noctium
export MIDNIGHT_PP="$PWD/build/verified-params"
export NOCTIUM_PAIR_WITNESS_PROOF_SRS="$MIDNIGHT_PP/bls_midnight_2p9"
export NOCTIUM_PAIR_CALLER_PROOF_SRS="$NOCTIUM_PAIR_WITNESS_PROOF_SRS"
export NOCTIUM_MINT_PROOF_SRS="$MIDNIGHT_PP/bls_midnight_2p15"
export NOCTIUM_BURN_FROM_PROOF_SRS="$MIDNIGHT_PP/bls_midnight_2p16"
export NOCTIUM_OPAQUE_BYTE_WITNESS_SRS_DIR="$MIDNIGHT_PP"
export NOCTIUM_BOUNDED_SCALARS_PROOF_SRS="$NOCTIUM_PAIR_WITNESS_PROOF_SRS"
export NOCTIUM_ZKIR_BUILD_DIR="$PWD/build/zkir"
export NOCTIUM_REPLAY_PARAMETERS="$MIDNIGHT_PP"
export NOCTIUM_REPLAY_FIXTURE="$work/../R5.current/prepared/fixture"
export NOCTIUM_TYPED_WITNESS_BUNDLE="$NOCTIUM_REPLAY_FIXTURE/bundle"
export NOCTIUM_SDK_BOUNDARY_REPORT="$work/../R6-i.current/boundary.json"
if [[ -n "${CHROME:-}" ]]; then
  export NOCTIUM_REFRESH_CHROME="$CHROME"
  export CHROME="$work/chrome"
  cat > "$CHROME" <<'BROWSER'
#!/usr/bin/env bash
exec "$NOCTIUM_REFRESH_CHROME" --headless --use-mock-keychain --password-store=basic --no-first-run "$@"
BROWSER
  chmod 700 "$CHROME"
fi
proof() { python3 -B "$P/$1.py" "${@:2}"; }
traced() { python3 -B scripts/proof_replay.py "$work" "$step" "$@"; }
replay() { python3 -B scripts/replay-native-220.py "$@"; }
require_input() {
  local name
  for name in "$@"; do
    if [[ -z "${!name:-}" ]]; then
      echo "Independent input required: $name" >&2
      exit 78
    fi
  done
}
measure() {
  local pattern=$1
  shift
  "$@" 2>&1 | tee "$work/last"
  grep -Eq "$pattern" "$work/last"
}
capture() {
  local output=$1
  shift
  "$@" > "$work/$output"
  python3 -B - "$work/$output" <<'PY'
import json,sys
from pathlib import Path
result = json.loads(Path(sys.argv[1]).read_bytes())
if not isinstance(result, dict) or not result or result.get("status") in ("failed", "rejected"):
    sys.exit("missing or refused report")
print(sys.argv[1], sorted(result))
PY
}
publish() {
  local name=$1
  shift
  capture "$name.json" "$@"
  staged+=("$name")
}
staged=()
record_pins() { python3 -B scripts/record_pins.py "$@"; }
export NOCTIUM_RECORD_STEP="$step"
NOCTIUM_PIN_REVIEW="$work/review-pins" python3 -B "$P/pin_review.py" "$step"
case "$step" in
  R1|R6-a0|R6-a1|R6-a4|R6-c|R6-c2|R6-e|R6-g|R6-h|R6-deployment|R6-records|R6-i|R6-i0|R9d-Bounded|R9d-Layout|R9d-Pairs)
    export NOCTIUM_PIN_REVIEW="$work/review-pins" ;;
esac
case "$step" in
  R8|R9d-ScalarWitness|R9d-Staged-upgrade|R9d-Counters|R9d-All|R13a|R13c|R14)
    require_input SDK_ARCHIVE SDK_ARCHIVE_SHA256
    printf '%s  %s\n' "$SDK_ARCHIVE_SHA256" "$SDK_ARCHIVE" | shasum -a 256 --check ;;
esac
case "$step" in
  R1)
    lake build noctium
    mkdir -p .lake/build/lib/lean/examples/openzeppelin
    lake env lean -o .lake/build/lib/lean/examples/openzeppelin/ConfidentialToken.olean examples/openzeppelin/ConfidentialToken.lean
    mkdir "$work/emissions"
    python3 -B "$P/pin_review.py" emissions "$work/emissions"
    replay committed --update
    measure ', 0 differed, 0 to correct' replay committed ;;
  R1a)
    replay bundles --update
    measure 'key bundles built, 0 differ' replay bundles ;;
  R2)
    lake build noctium
    python3 -B scripts/regenerate-snapshot-fixtures.py
    measure '^0 of [1-9][0-9]* fixture files changed' python3 -B scripts/regenerate-snapshot-fixtures.py ;;
  R3)
    "$compiler" compile examples/openzeppelin/ConfidentialToken.lean --target "$target" --emit ledger --emit witness --output "$work/mint"
    measure 'rejectedSubstitutions' proof check-confidential-token-mint --artifacts "$work/mint" ;;
  R4)
    bash scripts/check-clippy.sh
    measure 'Lean files checked, .* 0 wrong,' bash scripts/check-lean.sh
    for options in "--lib" "--features localnet --lib" "--features localnet --example native_client"; do
      read -ra flags <<< "$options"
      measure 'test result: ok[.] [1-9][0-9]* passed; 0 failed' cargo +1.100.0 test --locked --manifest-path runtime/Cargo.toml "${flags[@]}"
    done
    cargo +1.100.0 build --locked --manifest-path runtime/Cargo.toml --bin noctium-replay
    bash tests/project-new.sh
    bash tests/project-test.sh
    python3 -B tests/project-native.py
    node --test tests/project-session*.test.mjs
    python3 -B tests/project-dishonest.py
    node tests/project-report.ts
    python3 -B tests/project-review-pack.py
    python3 -B tests/test_guide_examples.py
    python3 -B tests/test_guide_messages.py
    python3 -B tests/test_package_bindings.py ;;
  R5)
    cargo +1.100.0 build --locked --manifest-path runtime/Cargo.toml --bin noctium-bundle
    node scripts/zkir/bootstrap-native.mjs build/zkir
    python3 -B "$T/prepare-qualification.py" --compiler "$compiler" --zkir build/zkir/bin/zkir \
      --bundler "$CARGO_TARGET_DIR/debug/noctium-bundle" --parameters "$MIDNIGHT_PP" "$work/prepared"
    python3 -B "$T/check-bundle-pins.py" --compile
    proof write-scalar-states "$work/prepared/fixture"
    measure '^0 of ' proof write-scalar-states --check "$work/prepared/fixture" ;;
  R6-a0)
    lake build Noctium.Verification.BoundedScalarsRelation Noctium.Verification.BoundedScalarsImpact Noctium.Verification.ArtifactCertificate
    proof check-bounded-scalars-policy --export-model "$work/model"
    python3 -B "$P/pin_review.py" model BOUNDED_POLICY_SHA256 "$work/model"
    require_input BOUNDED_POLICY_SHA256
    capture audit proof check-bounded-scalars-policy --trusted-model-sha256 "$BOUNDED_POLICY_SHA256" ;;
  R6-a4)
    measure '^Wrote ' proof record-bounded-scalars-audit ;;
  R6-a3)
    require_input NOCTIUM_PROOF_SERVER
    [[ "$NOCTIUM_PROOF_SERVER" =~ ^http://127\.0\.0\.1:[0-9]+/?$ ]]
    proof check-private-claim-lowering --output-dir "$work/lowering"
    proof check-private-claim-privacy --native-checker --output-dir "$work/privacy"
    "$compiler" compile examples/PrivateClaim.lean --target "$target" --output "$work/claim"
    node tests/private-claim-lowering-checker.mjs "$work/claim/claimRelation.zkir" "$PWD/build/zkir/bin/zkir" > "$work/proof.log"
    measure '^Wrote ' proof record-private-claim-evidence --lowering "$work/lowering" --privacy "$work/privacy" --claim-proof "$work/proof.log" ;;
  R6-a1)
    capture claim proof check-private-claim-audit --report
    capture bounded-scalars-elaboration.json proof check-foundation-elaboration BoundedScalars.apply
    capture private-claim-elaboration.json proof check-foundation-elaboration PrivateClaim.claim
    proof check-bounded-scalars-operation --export-model-only --output-dir "$work/model"
    python3 -B "$P/pin_review.py" model BOUNDED_OPERATION_SHA256 "$work/model/baseline-model.ndjson"
    require_input BOUNDED_OPERATION_SHA256
    capture audit proof check-bounded-scalars-operation --trusted-model-export "$work/model/baseline-model.ndjson" \
      --trusted-model-sha256 "$BOUNDED_OPERATION_SHA256" --output-dir "$work/audit-files"
    cp "$work/bounded-scalars-elaboration.json" "$work/private-claim-elaboration.json" "$D/"
    record_pins write elaboration ;;
  R6-a5)
    require_input CLAIM_AUTHORITY CLAIM_AUTHORITY_SHA256 CLAIM_CANDIDATE CLAIM_SOURCE_REPORT
    capture review proof review-private-claim-ledger --authority "$CLAIM_AUTHORITY" --authority-sha256 "$CLAIM_AUTHORITY_SHA256" \
      --bundle "$CLAIM_CANDIDATE" --source-report "$CLAIM_SOURCE_REPORT" ;;
  R6-a2)
    bash "$P/replay-private-claim-comparison.sh" build/zkir ;;
  R6-b)
    traced foundation-syntax bash "$P/replay-foundation-syntax.sh"
    traced foundation-supplement bash "$P/replay-foundation-supplement.sh" ;;
  R6-c1)
    mkdir "$work/escrow"
    bash "$P/build-eligibility-escrow.sh" "$work/escrow"
    test -d "$work/escrow/artifacts" ;;
  R6-core)
    unsandboxed=()
    if [[ "$(uname)" == Darwin ]]; then unsandboxed=(--local); fi
    measure '^24 targets ' proof check-core-promises "${unsandboxed[@]+"${unsandboxed[@]}"}" ;;
  R6-d2)
    measure 'Direct burn: 10 operands, 34 groups' bash "$P/replay-confidential-token-transfer.sh" ;;
  R6-e)
    traced observer bash "$P/replay-observer-policy.sh" ;;
  R6-g)
    traced mint-profile-model bash "$P/replay-mint-proof-profile.sh" --export-model "$work/model"
    python3 -B "$P/pin_review.py" model MINT_MODEL_SHA256 "$work/model"
    require_input MINT_MODEL_SHA256
    bash "$P/replay-mint-proof-profile.sh" --trusted-model-sha256 "$MINT_MODEL_SHA256" "$work/report" ;;
  R6-h)
    traced opaque-byte bash "$P/replay-opaque-byte-witness.sh" --require-native ;;
  R6-k)
    bash "$P/replay-bounded-scalars-cost.sh" build/zkir ;;
  R6-processor)
    bash "$P/replay-mint-processor-histories.sh" ;;
  R7-a)
    python3 -B scripts/check-compositions.py --emit
    bash "$P/replay-effect-calls.sh" --kernel "$work/effects"
    bash "$P/replay-either-key.sh" --kernel
    bash "$P/check-either-key-plan.sh" --kernel
    bash "$P/replay-either-key-hostile.sh"
    bash "$P/replay-cell-calls.sh" --kernel
    python3 -B scripts/check-compositions.py --effect-calls "$work/effects" ;;
  R7-b)
    RECORD_FIXED_BYTE_INDEX_DIAGNOSTIC=1 python3 -B scripts/run-compact-comparisons.py fixed-byte-index-diagnostic.mjs ;;
  R7-c)
    python3 -B scripts/compact_tools.py > "$work/compact-tools.txt"
    "$compiler" compile tests/modules/ForeignCurveGenericIdentity.lean --target "$target" --emit ledger --output "$work/native"
    for mode in --write --verify; do
      node tests/compact/curve25519-typed-admission.mjs "$(head -1 "$work/compact-tools.txt")" "$(tail -1 "$work/compact-tools.txt")" "$work/native" runtime/tests/fixtures/curve25519-typed-admission/receipt.json "$mode"
    done
    python3 -B scripts/run-compact-comparisons.py --jobs 2 jubjub-scalar-typed-admission.mjs ed25519-maximum-message.mjs mutual-helper-recursion.mjs unshielded-send-zero.mjs ;;
  R7-c2)
    measure '[1-9][0-9]* of [1-9][0-9]* comparison programs passed' python3 -B scripts/run-compact-comparisons.py --record --jobs 3 ;;
  R9a)
    python3 -B scripts/record-local-receipts.py "$@" | tee "$work/local"
    for path in "$@"; do grep -Fx "passed $path" "$work/local"; done ;;
  R9b)
    live=(python3 -B scripts/replay-live-receipts.py --cache "$MIDNIGHT_PP")
    "${live[@]}" --prepare "$@"
    "${live[@]}" --prepared --ledger-helper "$helpers/ledger.py" "$@" | tee "$work/live"
    for path in "$@"; do grep -Fx "recorded $path" "$work/live" >/dev/null; done
    diff -u <(printf 'recorded %s\n' "$@" | LC_ALL=C sort) <(grep '^recorded ' "$work/live" | LC_ALL=C sort)
    record_pins write live-receipts ;;
  R9c)
    export NOCTIUM_COIN_INPUTS="$work/inputs.json"
    measure '^Wrote .*coin-claims-localnet-receipt-v2.json$' node scripts/localnet10/coins.mjs fresh ;;
  R9c-local)
    export NOCTIUM_RAW_CLAIMS_OUTPUT="$work/raw-claims-localnet-receipt.json"
    measure '^Wrote .*raw-claims-localnet-receipt.json$' node scripts/localnet10/raw-claims.mjs
    measure '"circuit": "compactc"' node scripts/localnet10/counter.mjs
    grep -F '"circuit": "noctium"' "$work/last"
    for contract in counter claim; do
      measure 'real_rust_only_funded_deploy_and_call .*ok' node scripts/localnet10/runtime.mjs "$contract"
      grep -F '"circuitSha256":' "$work/last"
    done ;;
  R9d-Ticket-pair)
    capture ticket-live.json proof replay-ticket-pair --live "$work/ticket.json"
    python3 -B - "$P/replay-ticket-pair.py" "$work/ticket.json" "$work/ticket-live.json" <<'PY'
import json, runpy, sys
from pathlib import Path
replay = runpy.run_path(sys.argv[1])
summary = json.loads(Path(sys.argv[3]).read_bytes(), object_pairs_hook=replay["unique"])
replay["check_live_summary"](Path(sys.argv[2]), summary)
PY
    cp "$work/ticket.json" "$1"
    record_pins write ticket-pair
    proof replay-ticket-pair --check
    proof replay-ticket-pair --audit ;;
  R9d-Bounded)
    measure 'bounded apply public audit passed' proof replay-bounded-scalars-finality
    measure 'NOCTIUM_GUARDED_FINALITY=' proof replay-guarded-witness-finality
    measure 'funded registry and vault independently audited' proof replay-eligibility-escrow-funded
    cp build/experiments/bounded-finality/receipt.json "$D/bounded-scalars-funded-receipt.json"
    cp build/experiments/eligibility-funded/receipt.json "$D/eligibility-escrow-funded-receipt.json"
    record_pins write bounded ;;
  R9d-Confidential)
    proof replay-confidential-token-funded-public --include-dust --include-release | tee "$work/mint"
    for part in FUNDED DUST SETTLED_RELEASE; do grep -q "NOCTIUM_MINT_${part}_PUBLIC=" "$work/mint"; done ;;
  R9d-Standard)
    "$compiler" compile examples/StandardEvents.lean --target "$target" --emit ledger --output "$work/events"
    measure '6 mutations rejected' python3 -B scripts/check-standard-helper-event-delivery.py --artifacts "$work/events" --record ;;
  R9d-Outcomes)
    capture outcomes proof replay-live-outcomes merged expiry long-expiry
    for outcome in merged expiry long-expiry; do grep -qF "\"$outcome\"" "$work/outcomes"; done ;;
  R9d-Layout)
    bash "$P/build-layout-migration-bundles.sh" "$work/layout"
    capture report proof replay-layout-migration --live "$work/layout"
    measure 'checkedReceipts' node scripts/zkir/check-layout-migration.mjs "$work/report"
    cp "$work/report" "$1"
    record_pins write layout-migration
    proof replay-layout-migration --check ;;
  R6-c2)
    capture policy proof check-escrow-linked-policy --candidate "$1" --candidate-sha256 "${ESCROW_POLICY_SHA256:-}" --artifacts "$work/../R6-c1.current/escrow/artifacts"
    proof diff-escrow-linked-policy "$1" ;;
  R6-c)
    traced linked-escrow bash "$P/replay-eligibility-escrow-composition.sh" --with-proofs ;;
  R6-deployment)
    bash "$P/build-sdk-initializer-finality.sh" "$work/deployment" "$NOCTIUM_PAIR_WITNESS_PROOF_SRS" --produce
    cp "$work/deployment/initializer-deployment/report.json" "$1"
    cp "$work/deployment/initializer-deployment/corpus.json" "$2"
    record_pins write sdk-deployment ;;
  R6-i0)
    if ! python3 -B "$T/scalar_review.py"; then
      bash "$P/replay-sdk-scalar.sh" "$work/candidate" --first-pass || exit 78
      exit 1
    fi ;;
  R6-records)
    bash "$P/replay-sdk-boundaries.sh" > "$work/boundary.json"
    export NOCTIUM_SDK_BOUNDARY_REPORT="$work/boundary.json"
    bash "$P/replay-sdk-scalar.sh" "$work/records" --produce-records
    for record in "${@:1:8}"; do cp "$work/records/${record##*/}" "$record"; done
    record_pins write sdk-readbacks
    record_pins write sdk-registrations ;;
  R6-i)
    python3 -B scripts/evidence_pins.py --sdk
    traced sdk-boundaries bash "$P/replay-sdk-boundaries.sh" > "$work/boundary.json"
    export NOCTIUM_SDK_BOUNDARY_REPORT="$work/boundary.json"
    bash "$P/replay-sdk-scalar.sh" "$work/report" --check-records ;;
  R9d-Initializer)
    pinned=initializer
    publish sdk-initializer-finality proof replay-sdk-initializer-finality
    publish sdk-inspection-finality proof replay-sdk-initializer-finality --inspect
    publish sdk-generated-inspection-finality proof replay-sdk-initializer-finality --generated ;;
  R9d-Pairs)
    pinned=pairs
    mkdir -p "$work/full"
    cargo +1.100.0 build --locked --manifest-path runtime/Cargo.toml --features localnet --example sdk_pair_witness_receipt_audit
    "$compiler" compile contracts/WitnessSource.lean --target "$target" --emit ledger --emit witness --emit control --bindings typescript --output "$work/first"
    bash "$P/check-sdk-inventory.sh" "$work/full" "$work/first"
    registry="$work/full/sdk-registry.json"
    tools=(--parameters "$MIDNIGHT_PP" --zkir "$PWD/build/zkir/bin/zkir" --bundle-cli "$CARGO_TARGET_DIR/debug/noctium-bundle")
    proof build-sdk-pair-deployments --registry "$registry" --artifacts "$work/first" "${tools[@]}" --output "$work/pairs"
    bash tests/pair-private-caller.sh "$work/private"
    proof build-private-pair-caller --artifacts "$work/private/caller" "${tools[@]}" --output "$work/caller"
    pair=("$work/pairs/deployments.json" "$registry")
    publish sdk-pair-finality proof replay-sdk-pair-finality "${pair[@]}"
    publish sdk-pair-callee-recovery proof replay-sdk-pair-finality "${pair[@]}" --composed
    publish sdk-pair-callee-interruption proof replay-sdk-pair-finality "${pair[@]}" --composed --kill-after-cas
    publish sdk-private-pair-finality proof replay-private-pair-finality "${pair[@]}" "$work/caller/deployments.json"
    publish sdk-private-pair-interruption proof replay-private-pair-finality "${pair[@]}" "$work/caller/deployments.json" --interrupt-writer
    publish sdk-pair-witness-call proof replay-sdk-pair-witness-call "$work/pairs/pair-witness" "$registry"
    publish sdk-pair-witness-audit proof audit-sdk-pair-witness "$work/pairs/pair-witness" "$registry" "$CARGO_TARGET_DIR/debug/examples/sdk_pair_witness_receipt_audit" \
      --call "$work/sdk-pair-witness-call.json" ;;
  R6-i5)
    proof report-bounded-scalars --output-dir "$work/bounded"
    capture private-report proof check-private-claim-audit --report --check-negatives --proof-profile-output-dir "$work/private" ;;
  R8-rebuild)
    capture rebuild proof rebuild-sdk-scalar "$work/../R6-i.current/report" --srs "$NOCTIUM_PAIR_WITNESS_PROOF_SRS" \
      --restart "$NOCTIUM_SDK_RESTART"
    capture quotation proof rebuild-sdk-scalar "$work/../R6-i.current/report" --srs "$NOCTIUM_PAIR_WITNESS_PROOF_SRS" \
      --restart "$NOCTIUM_SDK_RESTART" --module-quotation --compare-rebuild "$work/rebuild"
    python3 -B scripts/review_scalar_records.py "$step" "$work"
    record_pins write sdk-rebuild
    cmp "$work/approved-pins.json" "scripts/record-pins/sdk-rebuild.json" ;;
  R6-i4)
    python3 -B "$T/scalar_review.py"
    test -s "$1" ;;
  R6-i-first-pass)
    if ! python3 -B "$T/scalar_review.py"; then
      bash "$P/replay-sdk-scalar.sh" "$work/candidate" --first-pass || exit 78
      exit 1
    fi
    python3 -B scripts/evidence_pins.py --sdk ;;
  R8-write)
    NOCTIUM_SCALAR_EDITION="$work/edition" bash "$P/replay-sdk-scalar.sh" "$work/report" > "$work/measurement" || { cat "$work/measurement"; exit 1; }
    cat "$work/measurement"
    python3 -B scripts/review_scalar_records.py "$step" "$work"
    record_pins write sdk-edition
    cmp "$work/approved-pins.json" "scripts/record-pins/sdk-edition.json" ;;
  R8)
    [[ -z "${NOCTIUM_SCALAR_EDITION:-}" ]] || { echo "R8 cannot write a scalar edition" >&2; exit 1; }
    traced sdk-operations bash "$P/replay-sdk-scalar.sh" "$work/report"
    printf '%s  %s\n' 5b03c25878f5d26c35c2a43d71ba7cfb6e0172daf3b938386d59689ed0e0d91d "$D/sdk-module-rebuild-2026-12-18.json" | shasum -a 256 --check
    python3 -B "$T/test_installed_archive.py" --archive "$SDK_ARCHIVE" ;;
  R9d-ScalarWitness)
    require_input CHROME
    mkdir "$work/local"
    bash "$T/prepare-localnet.sh" "$work/local" "$SDK_ARCHIVE"
    measure 'publicReceipts' python3 -B "$T/localnet.py" "$work/local" ;;
  R9d-Staged-upgrade)
    require_input SDK_RUNTIME SDK_RUNTIME_SHA256
    printf '%s  %s\n' "$SDK_RUNTIME_SHA256" "$SDK_RUNTIME" | shasum -a 256 --check
    export NOCTIUM_REPLAY_RUNTIME="$SDK_RUNTIME"
    export NOCTIUM_REPLAY_ADDON="$work/noctium_node.node"
    bash sdk/node/build.sh "$NOCTIUM_REPLAY_ADDON"
    pinned="staged-upgrade"
    bash "$P/build-verifier-maintenance-bundles.sh" "$work/bundles"
    stage() {
      local name=$1 mode=$2
      shift 2
      capture "$name.json" proof replay-staged-upgrade "$mode" "$work/bundles" "$@"
      measure 'checkedReceipts' node scripts/zkir/check-staged-upgrade.mjs "$work/$name.json"
      staged+=("$name")
    }
    stage sdk-staged-upgrade --live
    stage sdk-staged-upgrade-recovery --live-recovery
    stage sdk-staged-upgrade-node --live-node-recovery
    stage sdk-staged-upgrade-proposal --live-node-proposal
    stage sdk-staged-upgrade-installed --live-node-recovery --sdk-archive "$SDK_ARCHIVE" --sdk-sha256 "$SDK_ARCHIVE_SHA256"
    stage sdk-staged-upgrade-proposal-installed --live-node-proposal --sdk-archive "$SDK_ARCHIVE" --sdk-sha256 "$SDK_ARCHIVE_SHA256" ;;
  R9d-Counters)
    require_input CHROME
    pinned=counters
    bash "$P/build-private-counter-bundle.sh" "$work/counter"
    bash "$P/build-private-counter-bundle.sh" "$work/map" --map
    capture counter.json proof replay-sdk-counter-finality --archive "$SDK_ARCHIVE"
    capture map.json proof replay-sdk-counter-finality --archive "$SDK_ARCHIVE" --map
    publish private-counter-finality proof replay-private-counter-finality ;;
  R9d-All)
    proof replay-sdk-hosts --host rust --host node --archive "$SDK_ARCHIVE" ;;
  R6-i3)
    proof check-literals --before-host-recovery ;;
  R9d-deployment)
    require_input CLAIM_AUTHORITY_DIR CLAIM_AUTHORITY_SHA256 CLAIM_CANDIDATE
    printf '%s  %s\n' \
      7dd51aa6d0248da9d07126afaa335aa7df92bffc6d9d72c84c57651f253f8bd4 "$helpers/batch19/claim-ledger.py" \
      62d123a5a818d75b121bff3c804114691f5ab8701b139b82f2be8ed6032312c3 "$helpers/batch19/machine-paths.py" | shasum -a 256 --check
    if [[ -z "${NOCTIUM_RESUME_DEPLOYMENT:-}" ]]; then
      require_input NOCTIUM_REFRESH_SESSION
      cp -RL "$CLAIM_CANDIDATE" "$work/candidate"
      measure 'PRIVATE CLAIM RUN COMPLETE' python3 -B "$P/run-private-claim.py" "$PWD" "$work/run" \
        --helpers "$helpers/batch19" --authority-sha256 "$CLAIM_AUTHORITY_SHA256" \
        --authority "$CLAIM_AUTHORITY_DIR" --candidate "$work/candidate" --zkir "$PWD/build/zkir" --parameters "$MIDNIGHT_PP"
    fi
    python3 -B scripts/review_claim_deployment.py "$work"
    cmp "$work/../R6-a5.current/review" "$work/review-pins/ledger.json"
    cp "$work/review-pins/ledger.json" "$D/private-claim-ledger-review-2026-12-18.json"
    cp "$work/run/records/private-claim-current.json" "$work/run/records/private-claim-restored.json" tests/
    cp "$work/run/audit/audit.json" "$work/run/execution/deployment.json" "$work/run/public/native-toolchain.json" "$work/run/public/specification.json" tests/deployment57-public/
    cp "$work/run/material/native-bundle/manifest.json" tests/fixtures/claim-manifests/deployment.json
    proof record-claim-pins "$work/run"
    python3 -B tests/check-private-claim-current.py --raw "$work/run"
    python3 -B tests/check-private-claim-restored.py --raw "$work/run" ;;
  R9d-Private-claim)
    capture offline proof replay-private-claim-hosts --raw "$work/../R9d-deployment.current/run" --mode rust
    python3 -B scripts/review_claim_workload.py "$work"
    proof check-native-workload-evidence ;;
  R9d-receipts)
    require_input CLAIM_RUST CLAIM_RUST_SHA256 CLAIM_AUDITOR CLAIM_AUDITOR_SHA256
    state=$(cd "$work/.." && pwd -P)
    deployment=$(cd "$state/R9d-deployment.current" && pwd -P)
    [[ "${deployment%/*}" == "$state" && "${deployment##*/}" == R9d-deployment.* ]] || { echo "expected a sibling deployment run" >&2; exit 1; }
    args=(--raw "$deployment/run" --funding-cache "$MIDNIGHT_PP" --execute --host rust --drop-call-submit
          --auditor "$CLAIM_AUDITOR" --auditor-sha256 "$CLAIM_AUDITOR_SHA256" --rust-binary "$CLAIM_RUST" --rust-binary-sha256 "$CLAIM_RUST_SHA256")
    capture recovery proof replay-private-claim-receipts "${args[@]}"
    capture suffix proof replay-private-claim-receipts "${args[@]}" --verified-public-suffix
    cp "$work/recovery" "$1"
    cp "$work/suffix" "$2"
    python3 -B scripts/claim_fixtures.py
    record_pins write claim-fixtures
    record_pins write claim-recovery --program auditor "$CLAIM_AUDITOR_SHA256" --program rustTests "$CLAIM_RUST_SHA256" ;;
  R9d-claim)
    python3 -B tests/check-private-claim-current.py --raw "$work/../R9d-deployment.current/run"
    python3 -B tests/check-private-claim-restored.py --raw "$work/../R9d-deployment.current/run" ;;
  R6-a)
    NOCTIUM_FOUNDATION_WORK="$work" bash "$P/replay-foundation-source-profile.sh" source-v1 --bounded-completeness-output "$work/completeness" ;;
  R6-R6d-mint)
    "$compiler" compile examples/openzeppelin/ConfidentialToken.lean --target "$target" --emit ledger --emit witness --output "$work/mint"
    capture case proof replay-confidential-token-mint-case
    proof replay-confidential-token-funded-public --include-dust | tee "$work/funded"
    proof record-mint-replays --case "$work/case" --funded "$work/funded" --artifacts "$work/mint" ;;
  R6-d)
    traced mint-pair bash "$P/replay-mint-pair-history.sh" --with-native ;;
  R6-f)
    traced mint-record python3 -B tests/operation-policy/edits.py mint
    traced claim-record python3 -B tests/operation-policy/edits.py claim
    traced corpus python3 -B tests/proof-corpus/corpus.py
    python3 -B tests/operation-sequences/sequences.py --write
    measure '^operation sequences: .* checked' python3 -B tests/operation-sequences/sequences.py ;;
  R6-j)
    measure '^ok ' proof check-export-pins --proof-passes "$work/passes.json" --rebuild ;;
  R10)
    require_input SDK_LINUX_BUILD SDK_MACOS_BUILD
    python3 -B "$T/check-scalar-runs.py" "$work/../R8.current/report"
    cmp "$SDK_LINUX_BUILD" "$D/sdk-scalar-builders/linux.json"
    cmp "$SDK_MACOS_BUILD" "$D/sdk-scalar-builders/macos.json" ;;
  R11)
    measure "^Verified 20 Compact and 18 native coin citations$" python3 -B scripts/localnet10/coin_citations.py
    measure 'Validated Compact capability register:' python3 -B scripts/check-compact-capability-register.py --update
    python3 -B scripts/check-compact-capability-register.py
    python3 -B scripts/check-zkir-overloads.py
    python3 -B scripts/check-native-220.py --record-register ;;
  R11-pins)
    proof check-native-workload-evidence ;;
  R13c)
    require_input SDK_RUNTIME SDK_RUNTIME_SHA256 CHROME
    proof stage_scalar_fixture "$NOCTIUM_REPLAY_FIXTURE" "$work/k9"
    proof replay-typescript-rust-k7 "$SDK_ARCHIVE" "$SDK_ARCHIVE_SHA256" "$SDK_RUNTIME" "$SDK_RUNTIME_SHA256" "$work/k9"
    proof replay-confidential-token-full-bundles --output "$work/bundles"
    bash "$P/replay-inspect-payment-cost.sh"
    bash "$P/replay-mint-caller-native.sh"
    proof check-named-sdk-readbacks "$work/../R8.current/report"
    require_input NOCTIUM_PROOF_SERVER
    [[ "$NOCTIUM_PROOF_SERVER" =~ ^http://127\.0\.0\.1:[0-9]+/?$ ]]
    "$compiler" compile tests/HelperSource.lean --target "$target" --output "$work/helpers"
    for name in helperDirect helperComposed; do
      build/zkir/bin/zkir compile "$work/helpers/$name.zkir" "$work/helpers/$name.prover" "$work/helpers/$name.verifier"
    done
    measure '"identicalNativeRelations": true' node tests/helpers/qualify.mjs "$work/helpers" prove "$NOCTIUM_TYPED_WITNESS_BUNDLE/keys/entrypoint.verifier"
    cp "$work/helpers/helper-prove-evidence.json" "$1" ;;
  R13a)
    mkdir "$work/archive"
    bash "$T/prepare-replay-build.sh" "$work/archive" "$SDK_ARCHIVE" ;;
  R14)
    require_input CHROME RECOVERY_PROVIDER
    cmp "$SDK_ARCHIVE" "$work/../R13a.current/archive/sdk.tgz"
    measure 'Two Chrome workers shared one finalized call' python3 -B scripts/localnet/record-host-recovery.py \
      --package "$work/../R13a.current/archive/node_modules/@noctium/sdk/web" --provider "$RECOVERY_PROVIDER" --parameters "$MIDNIGHT_PP" --chrome "$CHROME" \
      --bundle "$NOCTIUM_TYPED_WITNESS_BUNDLE" --output "$work/recovery.json" --fresh-web "$work/../R13a.current/archive/web"
    python3 -B scripts/localnet/record-browser-indexer-state.py --web "$work/../R13a.current/archive/web" \
      --provider "$RECOVERY_PROVIDER" --parameters "$MIDNIGHT_PP" --chrome "$CHROME" \
      --bundle "$NOCTIUM_TYPED_WITNESS_BUNDLE" --output "$work/indexer"
    cp "$work/indexer/indexer-sdk-state-fixture.json" tests/
    cp "$work/indexer/indexer-sdk-state-receipt.json" "$D/"
    cp "$work/recovery.json" "$D/k7-host-recovery-receipt.json"
    cp "$work/fresh-localnet.json" sdk/web/tests/
    measure 'ok [0-9]+ - the Chrome run recovered one lost answer' node --test --test-reporter=tap sdk/web/tests/fresh-reply.test.mjs
    python3 -B scripts/localnet/check-host-recovery.py ;;
  R8-run-review)
    proof check-literals
    report="$work/../R8.current/report"
    python3 -B "$T/check-scalar-runs.py" "$report"
    proof sdk-operation-coverage "$report" --policy sdk-development-v1
    python3 -B tests/check-sdk-operation-coverage.py "$report" ;;
  R12-list)
    python3 -B scripts/run-native-checks.py --update
    python3 -B scripts/run-native-checks.py ;;
  R15)
    revision=$(git rev-parse HEAD)
    export NATIVE220_STATE="$work/matrix"
    replay run --min-free 60
    python3 -B scripts/review_native_rows.py "$work" "$revision" ;;
  R12)
    export NATIVE220_STATE="$work/matrix"
    replay rebind --min-free 60 --reviews "$work/reviews.tsv" --blockers "$work/blockers.json"
    python3 -B scripts/check-native-220.py --write-summary
    python3 -B scripts/check-native-220.py ;;
  R13)
    require_input RELEASE_SECOND_BUILD
    python3 -B scripts/release/release_manifest.py build --zkir "$PWD/build/zkir" --parameters "$MIDNIGHT_PP" --shared-lake-cache "$work/release"
    python3 -B scripts/release/release_manifest.py compare "$work/release" "$RELEASE_SECOND_BUILD"
    cp "$work/release/manifest.json" "$work/release/builder.json" "$D/release-manifest/"
    python3 -B scripts/release/release_manifest.py check "$D/release-manifest/manifest.json" ;;
  R16-pending)
    python3 -B scripts/reconcile_pending.py "$work" ;;
  R16-site)
    python3 -B scripts/check-native-220.py
    python3 -B scripts/review_site_counts.py "$work" ;;
  R16-review)
    python3 -B scripts/review-evidence.py "$work" "${KEEP_REVIEW:-}" ;;
  R16-quick)
    python3 -B scripts/rehearse-quick.py --full "$work"
    python3 -B scripts/check-live-record-runs.py ;;
  *) exit 2 ;;
esac
for name in "${staged[@]+"${staged[@]}"}"; do
  cp "$work/$name.json" "$D/$name.json"
done
if [[ -n "${pinned:-}" ]]; then record_pins write "$pinned"; fi
printf 'completed %s\n' "$step"
