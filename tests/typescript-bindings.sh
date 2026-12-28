#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
case "$#:${1:-}" in
  0:) native=false ;;
  1:--native-constructor) native=true ;;
  *) echo "usage: $0 [--native-constructor]" >&2; exit 2 ;;
esac
root=$PWD
mkdir -p build/experiments
scratch="$(mktemp -d "$PWD/build/experiments/typescript.XXXXXX")"
trap 'rm -rf "$scratch"' EXIT
cli=.lake/build/bin/noctium
sdk="$PWD/sdk/typescript"
profile=profiles/midnight-ledger-10-zkir-4.0.0-rc.2-target.json
compile() {
  "$cli" compile "$1" --target "$profile" --output "$scratch/$2" "${@:3}"
}
npm test --prefix "$sdk"
for out in first second; do
  compile contracts/WitnessSource.lean "$out" --emit ledger --emit witness --emit control --bindings typescript
done
diff -r "$scratch/first/bindings" "$scratch/second/bindings"
bash scripts/proofs/check-sdk-inventory.sh "$scratch" "$scratch/first"
bash scripts/proofs/check-sdk-native.sh "$scratch" "$scratch/first"
python3 -B tests/check-sdk-operation-registry.py "$scratch"
claim_roles=(--emit ledger --emit witness --emit control)
compile examples/PrivateClaim.lean claim "${claim_roles[@]}" --bindings typescript
claim_binding="$scratch/claim/bindings/typescript/PrivateClaim.claim.ts"
grep -Fq '"spent": sdk.nativeBoolMap' "$claim_binding"
grep -Fxq '  witnesses: {},' "$claim_binding"
test ! -e "$scratch/claim/PrivateClaim.claim.witness.json"
test ! -e "$scratch/claim/PrivateClaim.claim.witness.control.json"
if compile examples/PrivateClaim.lean unsupported-rust "${claim_roles[@]}" --bindings rust > "$scratch/rejected" 2>&1; then
  echo "PrivateClaim without a host witness unexpectedly received a Rust binding" >&2
  exit 1
fi
grep -Fq -- '--bindings rust requires a ledger entrypoint with a host witness' "$scratch/rejected"
test ! -e "$scratch/unsupported-rust"
compile examples/PrivateClaim.lean default-claim
compile examples/PrivateClaim.lean raw-claim "${claim_roles[@]}"
for out in default-claim raw-claim; do
  test -f "$scratch/$out/PrivateClaim.claim.zkir"
  test ! -e "$scratch/$out/bindings"
  test ! -e "$scratch/$out/PrivateClaim.claim.witness.json"
  test ! -e "$scratch/$out/PrivateClaim.claim.witness.control.json"
done
python3 -B - "$scratch/default-claim" "$scratch/raw-claim" <<'PYTHON'
import json
from pathlib import Path
import sys

for name in sys.argv[1:]:
    directory = Path(name)
    manifest = json.loads((directory / "noctium.json").read_bytes())
    assert not any(row["role"] in {"rustBinding", "typescriptBinding"} or row["file"].startswith("bindings/")
                   for row in manifest.get("artifacts", [])), "unrequested binding in PrivateClaim manifest"
    plan = json.loads((directory / "PrivateClaim.claim.impact.json").read_bytes())
    assert plan["contractName"] == "PrivateClaim" and plan["entrypoint"] == "claim"
    assert [row["kind"] for row in plan["state"] if row["name"] == "spent"] == [{"map": ["Native", "Bool"]}]
PYTHON
sed 's/allowCall/__proto__/g' contracts/ConstructorPreflight.lean > "$scratch/Unsafe.lean"
if compile "$scratch/Unsafe.lean" unsafe --emit ledger --bindings typescript > "$scratch/rejected" 2>&1; then
  echo "unsafe name accepted" >&2
  exit 1
fi
grep -Fq "unsupported or ambiguous name '__proto__'" "$scratch/rejected" || { cat "$scratch/rejected"; exit 1; }
lake env lean -DwarningAsError=true tests/TypeScriptProviderNames.lean
lake env lean -DwarningAsError=true tests/TypeScriptLedgerKinds.lean
compile examples/PrivateStateCounter.lean counter "${claim_roles[@]}" --bindings typescript
compile examples/PrivateStateCounter.lean counter-base "${claim_roles[@]}"
for suffix in impact.json witness.json witness.control.json zkir; do
  file="NoctiumExamples.PrivateStateCounter.advance.$suffix"
  cmp "$scratch/counter-base/$file" "$scratch/counter/$file"
done
compile contracts/WitnessSource.lean default
compile contracts/WitnessSource.lean rust --emit ledger --emit witness --bindings rust
test ! -e "$scratch/default/bindings"
test ! -e "$scratch/rust/bindings/typescript"
test -d "$scratch/rust/bindings/rust"
mkdir -p "$scratch/node_modules/@noctium" "$scratch/src"
ln -s "$sdk" "$scratch/node_modules/@noctium/sdk"
echo '{"type":"module"}' > "$scratch/package.json"
# Run the same reviewed client check in the source workflow before packaging.
mkdir "$scratch/web"
cp "$sdk/test/proof/app.ts" "$sdk/test/proof/recover.ts" \
  "$scratch/first/bindings/typescript/TypedWitness.ScalarWitness.claim.ts" "$scratch/"
node "$sdk/test/shared-client.mjs" "$scratch"
node "$sdk/test/shared-client-schedules.mjs" "$scratch"
node "$sdk/test/generated-read-epoch.mjs" "$scratch"
node "$sdk/test/transaction-host.mjs" "$scratch/TypedWitness.ScalarWitness.claim.ts"
NOCTIUM_PAIR_CALL_ARGUMENTS_BINDING="$scratch/first/bindings/typescript/TypedWitness.PairCallArguments.claim.ts" \
  node --test "$sdk/test/named-result-host.mjs" "$sdk/test/named-result-recovery.mjs"
cp "$sdk/test/generated/caller.ts" "$sdk/test/generated/private-counter.ts" "$scratch/src/"
cat > "$scratch/src/private-claim-types.ts" <<'TS'
import type { State } from "./PrivateClaim.claim.js"

type Assert<T extends true> = T
type Equal<A, B> = (<T>() => T extends A ? 1 : 2) extends
  (<T>() => T extends B ? 1 : 2) ? true : false

export type SpentIsNativeBoolMap = Assert<Equal<State["spent"], {
  get(key: bigint): boolean | undefined
}>>
TS
for dir in first ctor counter claim; do
  cp "$scratch/$dir"/bindings/typescript/*.ts "$scratch/src/"
done
sed 's/allowCall/permitted/g' contracts/ConstructorPreflight.lean > "$scratch/Renamed.lean"
compile "$scratch/Renamed.lean" renamed --emit ledger --bindings typescript
cd "$scratch"
node --input-type=module <<'JS'
import assert from "node:assert/strict"
import {readFileSync} from "node:fs"
import {createHash} from "node:crypto"
for (const [dir, count] of [["first", 4], ["ctor", 1], ["counter", 1], ["claim", 1]]) {
  const rows = JSON.parse(readFileSync(dir + "/noctium.json")).artifacts.filter(r => r.role === "typescriptBinding")
  assert.equal(rows.length, count)
  for (const row of rows) {
    assert.equal(row.abiVersion, 1)
    assert.equal(row.sha256, createHash("sha256").update(readFileSync(dir + "/" + row.file)).digest("hex"))
  }
}
JS
check() {
  "$sdk/node_modules/.bin/tsc" --strict --target ES2022 --exactOptionalPropertyTypes \
    --noUncheckedIndexedAccess --outDir dist "$@" src/*.ts
}
check --module NodeNext --lib ES2022 --declaration
check --module ESNext --moduleResolution Bundler --lib ES2022,DOM --noEmit
node dist/caller.js
node dist/private-counter.js
if "$native"; then
  node "$sdk/test/generated/constructor-frames.mjs" "$scratch/dist/ConstructorPreflight.inspect.js" > constructor.ndjson
  (
    cd "$root"
    lake build Noctium.Verification
    export LEAN_PATH="$scratch/imports:$(lake env printenv LEAN_PATH)"
    for module in SDKConstructorInspectPolicy SDKConstructorInspectVerification \
      SDKInitializerPolicy SDKInitializerVerification SDKInitializerRelation \
      SDKInitializerBridge SDKInitializerOperation SDKInitializerABI; do
      lean -D Elab.async=false -D warningAsError=true \
        -o "$scratch/imports/proofs/$module.olean" "proofs/$module.lean"
    done
    lean -D Elab.async=false -D warningAsError=true --run scripts/proofs/SDKInitializerABI.lean \
      "$scratch/ctor/ConstructorPreflight.inspect.impact.json" > "$scratch/constructor-lean.ndjson"
    cmp "$scratch/constructor-lean.ndjson" "$scratch/constructor.ndjson"
    export NOCTIUM_CONSTRUCTOR_PREFLIGHT_DIR="$scratch/ctor"
    export NOCTIUM_CONSTRUCTOR_SDK_FRAMES="$scratch/constructor.ndjson"
    export NOCTIUM_INSPECTION_SDK_RESULTS="$scratch/inspection.json"
    names=(generated_constructor_initial_bytes_cover_uint16 generated_inspection_reads_native_cells)
    cargo +1.100.0 test --locked --offline --manifest-path runtime/Cargo.toml \
      --test constructor_preflight \
      -- --ignored --exact --color never --format pretty "${names[@]}" | tee "$scratch/constructor.log"
    for name in "${names[@]}"; do
      grep -Fxq "test $name ... ok" "$scratch/constructor.log"
    done
  )
  cp "$sdk/test/generated/inspect-native.mjs" dist/
  node dist/inspect-native.mjs
fi
cp renamed/bindings/typescript/*.ts src/
if check --module NodeNext --noEmit > stale.log; then
  echo "stale caller accepted" >&2
  exit 1
fi
grep -Fq 'allowCall' stale.log
echo 'Generated binding checks passed, including stale caller rejection.'
