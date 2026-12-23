#!/usr/bin/env bash
# Build unchanged archived applications in new copies. No wallet or submission.
#   check.sh               include the Chrome check, then remove the copies
#   check.sh --record DIR  never start Chrome, keep the copies and write DIR/evidence.json
set -euo pipefail
sdk=$(cd "$(dirname "$0")" && pwd)
record=
if [[ $# == 2 && $1 == --record ]]; then
  record=1
  mkdir -- "$2"
  work=$(cd "$2" && pwd)
  cd "$sdk/../.."
elif [[ $# == 0 ]]; then
  cd "$sdk/../.."
  mkdir -p build/experiments
  work=$(mktemp -d "$PWD/build/experiments/midnight-apps.XXXXXXXX")
  trap 'rm -rf -- "$work"' EXIT
else
  echo "Usage: $0 [--record NEW_DIRECTORY]" >&2
  exit 2
fi
results="$work/results"
mkdir "$results"
export npm_config_ignore_scripts=true npm_config_audit=false npm_config_fund=false
unset NODE_PATH
status=0
node --import "$sdk/no-network.mjs" -e 'fetch("http://127.0.0.1:49151")' 2>"$work/error" || status=$?
[[ $status == 97 ]] || {
  echo "The network guard let a connection through" >&2
  exit 1
}
# Run an archived CLI entry point, choosing Exit at its wallet menu.
start_cli() {
  printf '3\n' | node --no-warnings --import "$sdk/no-network.mjs" \
    --experimental-specifier-resolution=node --loader ts-node/esm "$1" | tee "$2"
}
archive() {
  local name=$1 source pin
  pin=$(node -p 'JSON.parse(fs.readFileSync(process.argv[1]))[process.argv[2]].commit' "$sdk/archives.json" "$name")
  if [[ -n ${NOCTIUM_ARCHIVE_ROOT:-} ]]; then
    source="$NOCTIUM_ARCHIVE_ROOT/$name"
    test -d "$source"
  else
    source="https://github.com/midnightntwrk/example-$name.git"
  fi
  git clone -q --no-hardlinks --no-checkout "$source" "$work/$name"
  git -C "$work/$name" -c core.autocrlf=false checkout -q --detach "$pin"
  python3 -B "$sdk/evidence.py" archive "$name" "$work/$name" --pristine
}
archive counter
archive bboard
for name in counter bboard; do
  contract=Counter
  if [[ $name == bboard ]]; then contract=BBoard; fi
  compiled="$work/$name-compiled"
  app="$work/$name"
  .lake/build/bin/noctium compile "examples/midnight/$contract.lean" \
    --target profiles/midnight-ledger-9-zkir-3.2.1-target.json --output "$compiled"
  node "$sdk/install.mjs" "$name" "$compiled" "$app"
  for file in "$compiled"/*.json; do
    cp "$file" "$work/original"
    node --input-type=module - "$file" <<'JS'
import { readFileSync, writeFileSync } from 'node:fs'
const file = process.argv[2]
const data = JSON.parse(readFileSync(file))
if (file.endsWith('/noctium.json')) data.targetProfile.ledger = '8.0.3'
else if (data.entrypoint === 'increment') data.operations[1].amount = 2
else data.guards.pop() // Drop the occupancy or owner check.
writeFileSync(file, JSON.stringify(data))
JS
    if node "$sdk/install.mjs" "$name" "$compiled" "$work/invalid" 2>"$work/error"; then
      echo "Accepted altered artifact: $file" >&2
      exit 1
    fi
    grep -Fq "Unsupported Noctium artifact: $(basename "$file")" "$work/error"
    echo "Rejected altered $(basename "$file")" | tee -a "$results/$name-altered.log"
    mv "$work/original" "$file"
  done
  (
    cd "$app"
    npm ci --ignore-scripts
    npm run typecheck -w contract
    npm run build -w contract
    if [[ $name == counter ]]; then
      npm test -w contract -- --reporter=default --reporter=json --outputFile.json="$results/counter-tests.json"
      npm run typecheck -w counter-cli
      npm run build -w counter-cli
      cp "$sdk/counter/check.mjs" counter-cli/
      (
        cd counter-cli
        node --no-warnings --experimental-specifier-resolution=node --loader ts-node/esm check.mjs
        start_cli src/preview.ts "$results/counter-cli.log"
      )
    else
      npm test -w contract -- --run --reporter=default --reporter=json --outputFile.json="$results/bboard-tests.json"
      cp "$sdk/bboard/check.mjs" .
      node check.mjs "$results/bboard-rejections.json"
      npm run build -w api
      npm run build -w bboard-cli
      cp "$sdk/bboard/cli.mjs" bboard-cli/
      (cd bboard-cli && start_cli cli.mjs "$results/bboard-cli.log")
      npm run typecheck -w bboard-ui
      cp "$sdk"/bboard/{offline.html,offline.jsx,build-ui.mjs,browser.mjs} bboard-ui/
      (cd bboard-ui && node build-ui.mjs)
      if [[ -z $record ]]; then
        npm install --prefix "$work" --no-save playwright-core@1.56.1
        (cd bboard-ui && node browser.mjs)
      fi
    fi
    git diff --exit-code HEAD
  )
  python3 -B "$sdk/evidence.py" archive "$name" "$app"
done
if [[ -n $record ]]; then
  python3 -B "$sdk/evidence.py" record "$work"
fi
echo "Both archived Ledger 8 simulator replays passed. No deployment or transaction proof."
