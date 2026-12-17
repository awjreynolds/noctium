#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/../../.."
: "${CHROME:?Set the absolute Chrome path}"
package="${1:?Pass the private SDK tarball}"
source scripts/noctium-dev-env.sh
mkdir -p build/experiments
scratch="$(mktemp -d "$PWD/build/experiments/journal.XXXXXX")"
trap 'rm -rf "$scratch"' EXIT
lean -DwarningAsError=true proofs/SDKJournal.lean
lean -DwarningAsError=true proofs/SDKRecovery.lean
test_name=client::tests::directory_journal_restart_stale_writer_conflict_and_private_permissions
cargo +1.100.0 test --locked --manifest-path runtime/Cargo.toml --lib \
  --no-default-features --features localnet,zkir-321 "$test_name" -- --exact --color never \
  | tee "$scratch/rust.log"
grep -Fxq "test $test_name ... ok" "$scratch/rust.log"
mkdir "$scratch/web"
for name in noctium_witness.js noctium_witness.d.ts; do
  tar -xOf "$package" "package/web/$name" > "$scratch/web/$name"
done
cp sdk/web/tests/{browser-localnet.ts,journal-replay.mjs} "$scratch/web/"
sdk/typescript/node_modules/.bin/tsc --strict --target ES2022 --module ESNext \
  --moduleResolution bundler --lib ES2022,ESNext.Disposable,WebWorker "$scratch/web/browser-localnet.ts"
printf '<!doctype html><script type="module" src="./journal-replay.mjs"></script>' > "$scratch/web/index.html"
python3 sdk/web/tests/proof-replay.py "$scratch/web" "$CHROME"
