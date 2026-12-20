#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/../../.."
: "${CHROME:?Set the absolute Chrome path}"
package="${1:?Pass the private SDK tarball}"
source scripts/noctium-dev-env.sh
mkdir -p build/experiments
scratch="$(mktemp -d "$PWD/build/experiments/journal.XXXXXX")"
trap 'rm -rf "$scratch"' EXIT
bash scripts/proofs/check-sdk-approval.sh
mkdir -p "$scratch/imports/proofs"
(
  export LEAN_PATH="$scratch/imports:$(lake env printenv LEAN_PATH)"
  lean -DElab.async=false -DwarningAsError=true -o "$scratch/imports/proofs/SDKJournal.olean" proofs/SDKJournal.lean
  lean -DElab.async=false -DwarningAsError=true -o "$scratch/imports/proofs/SDKTwoWriterRecovery.olean" proofs/SDKTwoWriterRecovery.lean
  lean -DElab.async=false -DwarningAsError=true scripts/proofs/SDKTwoWriterRecovery.lean
  "$(lake env which leanexport)" proofs.SDKTwoWriterRecovery -- \
    Noctium.SDKTwoWriterRecovery.{independent_recovery,mixed_reachable} \
    propext Classical.choice Quot.sound > "$scratch/two-writers.ndjson"
  lake env leanchecker --from-export "$scratch/two-writers.ndjson"
)
lean -DwarningAsError=true -o "$scratch/imports/proofs/SDKPersistence.olean" proofs/SDKPersistence.lean
LEAN_PATH="$scratch/imports" lean -DwarningAsError=true --run scripts/proofs/SDKPersistence.lean
LEAN_PATH="$scratch/imports" lean -DwarningAsError=true -o "$scratch/imports/proofs/SDKPersistenceDriver.olean" proofs/SDKPersistenceDriver.lean
LEAN_PATH="$scratch/imports" lean -DwarningAsError=true --run scripts/proofs/SDKPersistenceDriver.lean > "$scratch/driver.tsv"
driver=native_client::tests::persistence_tests::lean_prebroadcast
NOCTIUM_PERSISTENCE_TRACES="$scratch/driver.tsv" cargo +1.100.0 test --locked --manifest-path runtime/Cargo.toml --lib \
  --no-default-features --features localnet,zkir-321 "$driver" -- --ignored --exact --color never \
  | tee "$scratch/driver.log"
grep -Fxq "test $driver ... ok" "$scratch/driver.log"
LEAN_PATH="$scratch/imports" lean -DElab.async=false -DwarningAsError=true -o "$scratch/imports/proofs/SDKTerminalPersistence.olean" proofs/SDKTerminalPersistence.lean
bash scripts/proofs/check-sdk-terminal-persistence.sh "$scratch"
LEAN_PATH="$scratch/imports" lean -DwarningAsError=true --run scripts/proofs/SDKTerminalPersistenceDriver.lean > "$scratch/terminal.tsv"
terminal=native_client::tests::persistence_tests::lean_terminal_persistence
NOCTIUM_TERMINAL_PERSISTENCE_TRACES="$scratch/terminal.tsv" cargo +1.100.0 test --locked --manifest-path runtime/Cargo.toml --lib \
  --no-default-features --features localnet,zkir-321 "$terminal" -- --ignored --exact --color never \
  | tee "$scratch/terminal.log"
grep -Fxq "test $terminal ... ok" "$scratch/terminal.log"
suite=client::tests::directory_journal_
cargo +1.100.0 test --locked --manifest-path runtime/Cargo.toml --lib \
  --no-default-features --features localnet,zkir-321 "$suite" -- --color never \
  | tee "$scratch/rust.log"
for test_name in restart_stale_writer_conflict_and_private_permissions retries_lost_initial_persist_acknowledgement \
    only_one_fresh_attempt_dispatches_identical_bytes; do
  grep -Fxq "test ${suite}${test_name} ... ok" "$scratch/rust.log"
done
bash tests/pair-private-caller.sh "$scratch/private-pair"
linked=private_caller_and_callee_stage_and_assemble_linked_calls
NOCTIUM_PRIVATE_CALLER_ARTIFACTS="$scratch/private-pair" cargo +1.100.0 test --locked \
  --manifest-path runtime/Cargo.toml --no-default-features --features zkir-321 \
  --test private_caller_pair -- "$linked" --ignored --exact --color never --format pretty \
  | tee "$scratch/linked.log"
grep -Fxq "test $linked ... ok" "$scratch/linked.log"
pair=localnet::journal::tests::same_transaction_namespaces_recover_
cargo +1.100.0 test --locked --manifest-path runtime/Cargo.toml --lib \
  --no-default-features --features localnet,zkir-321 "$pair" -- --color never --format pretty \
  | tee "$scratch/two-writers.log"
for outcome in independent_commits mixed_outcomes; do
  grep -Fxq "test ${pair}${outcome} ... ok" "$scratch/two-writers.log"
done
composed=client::tests::composed_callee::
cargo +1.100.0 test --locked --manifest-path runtime/Cargo.toml --lib \
  --no-default-features --features localnet,zkir-321 "$composed" -- --color never --format pretty \
  | tee "$scratch/composed.log"
for test_name in \
    paired_cold_recovery_finishes_an_interrupted_rejection_without_chain_or_cas \
    paired_cold_recovery_replays_each_lost_cas_acknowledgement \
    paired_dispatch_recovers_preparation_without_repeating_submission \
    paired_one_submission_commits_both_journals_after_finality \
    paired_refusals::paired_refusal_rejects_bad_digest_and_single_journal_loaders \
    paired_refusals::paired_refusal_rejects_either_empty_journal \
    paired_refusals::paired_refusal_rejects_incomplete_finality_without_private_writes \
    paired_refusals::paired_refusal_rejects_repeated_id_or_namespace \
    paired_refusals::paired_refusal_rejects_wrong_roles \
    paired_rejects_crossed_peers_and_runtime_replacements \
    paired_stale_namespace_conflicts_independently_and_preserves_the_other_commit; do
  grep -Fxq "test ${composed}${test_name} ... ok" "$scratch/composed.log"
done
race=client::tests::competing_attempts::concurrent_distinct_attempts_recover_after_lost_cas_replies
cargo +1.100.0 test --locked --manifest-path runtime/Cargo.toml --lib \
  --no-default-features --features localnet,zkir-321 "$race" -- --exact --color never \
  | tee "$scratch/race.log"
grep -Fxq "test $race ... ok" "$scratch/race.log"
delayed=delayed_acceptance_distinguishes_stale_revision_from_terminal_phase
cargo +1.100.0 test --locked --manifest-path runtime/Cargo.toml --test delayed_acceptance \
  --no-default-features --features localnet,zkir-321 "$delayed" -- --exact --color never \
  | tee "$scratch/delayed.log"
grep -Fxq "test $delayed ... ok" "$scratch/delayed.log"
mkdir "$scratch/web"
for name in noctium_witness.js noctium_witness.d.ts; do
  tar -xOf "$package" "package/web/$name" > "$scratch/web/$name"
done
cp sdk/web/tests/{browser-localnet.ts,journal-replay.mjs} "$scratch/web/"
sdk/typescript/node_modules/.bin/tsc --strict --target ES2022 --module ESNext \
  --moduleResolution bundler --lib ES2022,ESNext.Disposable,WebWorker "$scratch/web/browser-localnet.ts"
printf '<!doctype html><script type="module" src="./journal-replay.mjs"></script>' > "$scratch/web/index.html"
python3 sdk/web/tests/proof-replay.py "$scratch/web" "$CHROME" --journal
