#!/usr/bin/env bash
# Build unchanged archived applications in new copies. No wallet or submission.
set -euo pipefail
cd "$(dirname "$0")/../.."
sdk="$PWD/sdk/midnight"
mkdir -p build/experiments
work=$(mktemp -d "$PWD/build/experiments/midnight-apps.XXXXXXXX")
trap 'rm -rf -- "$work"' EXIT
export npm_config_ignore_scripts=true npm_config_audit=false npm_config_fund=false
unset NODE_PATH
archive() {
  local name=$1 pin=$2 source
  if [[ -n ${NOCTIUM_ARCHIVE_ROOT:-} ]]; then
    source="$NOCTIUM_ARCHIVE_ROOT/$name"
    test -d "$source"
  else
    source="https://github.com/midnightntwrk/example-$name.git"
  fi
  git clone -q --no-hardlinks --no-checkout "$source" "$work/$name"
  git -C "$work/$name" checkout -q --detach "$pin"
  test "$(git -C "$work/$name" rev-parse HEAD)" = "$pin"
}
archive counter 273f083ab36a52407f16ec9a9796d902226e05d6
archive bboard 28b5603602e62934edabdcf027ff180968b7cdf7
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
    echo "Rejected altered $(basename "$file")"
    mv "$work/original" "$file"
  done
  (
    cd "$app"
    # Both archived locks use the legacy peer dependency layout.
    npm ci --legacy-peer-deps
    npm run typecheck -w contract
    npm run build -w contract
    if [[ $name == counter ]]; then
      npm test -w contract
      npm run typecheck -w counter-cli
      npm run build -w counter-cli
      cp "$sdk/counter/check.mjs" counter-cli/
      (
        cd counter-cli
        node --no-warnings --experimental-specifier-resolution=node --loader ts-node/esm check.mjs
        printf '3\n' | node --no-warnings --experimental-specifier-resolution=node --loader ts-node/esm src/preview.ts > "$work/counter-cli.log"
        grep -F 'Wallet Setup' "$work/counter-cli.log"
      )
    else
      npm test -w contract -- --run
      cp "$sdk/bboard/check.mjs" .
      node check.mjs
      npm run build -w api
      npm run build -w bboard-cli
      cp "$sdk/bboard/cli.mjs" bboard-cli/
      (cd bboard-cli && printf '3\n' | node --no-warnings --experimental-specifier-resolution=node --loader ts-node/esm cli.mjs)
      npm run typecheck -w bboard-ui
      cp "$sdk"/bboard/{offline.html,offline.jsx,build-ui.mjs,browser.mjs} bboard-ui/
      npm install --prefix "$work" --no-save playwright-core@1.56.1
      (cd bboard-ui && node build-ui.mjs && node browser.mjs)
    fi
    git diff --exit-code HEAD
  )
done
echo "Both archived Ledger 8 simulator replays passed. No deployment or transaction proof."
