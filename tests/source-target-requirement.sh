#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
cli="$PWD/.lake/build/bin/noctium"
scratch=$(mktemp -d)
trap 'rm -rf "$scratch"' EXIT

cat > "$scratch/TargetRequirement.lean" <<'LEAN'
import Noctium.Frontend
open scoped Noctium

set_option noctium.requiredTarget "midnight-ledger-10-zkir-4.0.0-rc.2"

noctium_circuit targetRequirement where
  output result : Native := 7
end
LEAN
source="$scratch/TargetRequirement.lean"
target=profiles/midnight-ledger-10-zkir-4.0.0-rc.2-target.json
other="$scratch/older-target.json"
sed "s/midnight-ledger-10-zkir-4.0.0-rc.2/midnight-ledger-9-zkir-3.2.1/" "$target" > "$other"
"$cli" check "$source" --target "$target"
"$cli" compile "$source" --target "$target" --emit standalone --output "$scratch/matched"
test -s "$scratch/matched/targetRequirement.zkir"

if "$cli" check "$source" --target "$other" > "$scratch/check-error" 2>&1; then
  exit 1
fi
if "$cli" compile "$source" --target "$other" --output "$scratch/mismatched" \
    > "$scratch/compile-error" 2>&1; then
  exit 1
fi
for operation in check compile; do
  grep -F "unsupported target profile name 'midnight-ledger-9-zkir-3.2.1', expected 'midnight-ledger-10-zkir-4.0.0-rc.2'" \
    "$scratch/$operation-error" > /dev/null
done
test ! -e "$scratch/mismatched"

sed 's/midnight-ledger-10-zkir-4.0.0-rc.2/unknown-profile/' "$source" > "$scratch/Unknown.lean"
if "$cli" check "$scratch/Unknown.lean" --target "$target" > "$scratch/unknown-error" 2>&1; then
  exit 1
fi
grep -F "unknown Noctium source target requirement 'unknown-profile'" "$scratch/unknown-error" > /dev/null

# A requirement stored in an imported module must survive through its .olean
# and apply to a source that imports it indirectly.
mkdir -p "$scratch/imports"
cat > "$scratch/imports/Pinned.lean" <<'LEAN'
import Noctium.Frontend
open scoped Noctium
noctium_require_target "midnight-ledger-10-zkir-4.0.0-rc.2"
LEAN
cat > "$scratch/imports/Relay.lean" <<'LEAN'
import Pinned
LEAN
lake env lean --root="$scratch/imports" -o "$scratch/imports/Pinned.olean" \
  "$scratch/imports/Pinned.lean"
lean_path="$scratch/imports:$PWD/.lake/build/lib/lean"
env LEAN_PATH="$lean_path" lean --root="$scratch/imports" -o "$scratch/imports/Relay.olean" \
  "$scratch/imports/Relay.lean"

cat > "$scratch/TransitiveRequirement.lean" <<'LEAN'
import Relay
import Noctium.Frontend
open scoped Noctium
noctium_circuit transitiveRequirement where
  output result : Native := 7
end
LEAN
transitive="$scratch/TransitiveRequirement.lean"
env LEAN_PATH="$lean_path" "$cli" check "$transitive" --target "$target"
env LEAN_PATH="$lean_path" "$cli" compile "$transitive" --target "$target" \
  --emit standalone --output "$scratch/transitive-matched"
test -s "$scratch/transitive-matched/transitiveRequirement.zkir"

cat > "$scratch/UnknownCommand.lean" <<'LEAN'
import Noctium.Frontend
open scoped Noctium
noctium_require_target "unknown-profile"
noctium_circuit unknownCommand where
  output result : Native := 7
end
LEAN
if "$cli" check "$scratch/UnknownCommand.lean" --target "$target" \
    > "$scratch/unknown-command-error" 2>&1; then
  echo 'unknown noctium_require_target profile passed check' >&2
  exit 1
fi
grep -F "unknown Noctium source target requirement 'unknown-profile'" \
  "$scratch/unknown-command-error" > /dev/null
