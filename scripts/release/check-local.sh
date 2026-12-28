#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")/../.."
tests/installed-paths.sh
node tests/project-parameters.ts
node tests/installed-parameters.ts
clone=$(pwd -P)
common=$(git rev-parse --path-format=absolute --git-common-dir)
common=${common%/.git}
tmp=$(mktemp -d /private/tmp/noctium-install.XXXXXXXX)
trap 'rm -rf "$tmp"' EXIT
release="$tmp/Local Release"
cp -cR build/noctium-macos-arm64 "$release"
mkdir "$tmp/home" "$tmp/work"
cd "$tmp/work"
policy="(version 1)(allow default)(deny file-read* file-write* (subpath \"$clone\") (subpath \"$common\"))(deny network*)"
isolated() {
  /usr/bin/env -i HOME="$tmp/home" PATH="$release/bin:/usr/bin:/bin" TMPDIR="$tmp/" \
    /usr/bin/sandbox-exec -p "$policy" "$@"
}
reject() {
  local expected=$1 status=0
  shift
  isolated "$@" > "$tmp/rejected" 2>&1 || status=$?
  if ((status == 0 || status > 127)) || ! grep -iF "$expected" "$tmp/rejected"; then
    cat "$tmp/rejected" >&2
    exit 1
  fi
  echo "PASS refused $expected"
}
test "$(ls -A "$release/bin")" = noctium
isolated noctium --help > "$tmp/help"
time isolated noctium new Price | tee "$tmp/new"
for cmd in report authority localnet; do grep -F "noctium $cmd" "$tmp/help"; done
grep -F 'noctium authority Price' "$tmp/new"
grep -F 'noctium test Price' "$tmp/new"
echo 'PASS installed help and starter advice'
test -s Price/Brief.json
cd Price
reject 'unfilled Brief.json' noctium report . --output report.json
isolated noctium authority . > "$tmp/authority" 2>&1
grep 'missing' "$tmp/authority"
reject 'Choose who' noctium localnet .
cp Contract.lean "$tmp/original"
printf '\n#eval IO.FS.readFile "%s/lean-toolchain"\n' "$clone" >> Contract.lean
reject 'Operation not permitted' noctium test
mv "$tmp/original" Contract.lean
cp lake-manifest.json "$tmp/manifest"
sed -i '' 's/noctium-/noctium-wrong-/' lake-manifest.json
reject 'different Noctium or Lean release' noctium test
mv "$tmp/manifest" lake-manifest.json
cp lean-toolchain "$tmp/toolchain"
printf 'leanprover/lean4:v0.0.0\n' > lean-toolchain
reject 'different Noctium or Lean release' noctium test
mv "$tmp/toolchain" lean-toolchain
cp "$release/SHA256SUMS" "$tmp/sums"
printf '\n' >> "$release/SHA256SUMS"
reject 'mismatched Noctium release manifest' noctium new Other
mv "$tmp/sums" "$release/SHA256SUMS"
printf '\n' >> "$release/template/Contract.lean"
reject 'template/Contract.lean: FAILED' noctium new Other
sed -i '' '$d' "$release/template/Contract.lean"
for part in scripts/project-report.ts profiles/pins.json libexec/native_client noctium/.lake/build/lib/lean/Noctium/Testing.olean libexec/noctium-replay; do
  mv "$release/$part" "$tmp/part"
  reject "$part: FAILED" noctium test
  mv "$tmp/part" "$release/$part"
done
for part in toolchain/lib/lean/Init.olean toolchain/lib/lean/libleanshared.dylib; do
  cp -c "$release/$part" "$tmp/original"
  printf '\n' >> "$release/$part"
  reject "$part: FAILED" noctium --version
  mv "$tmp/original" "$release/$part"
done
cp Contract.lean "$tmp/working"
sed -i '' '/assert eq(current, seen)/d' Contract.lean
reject 'FAIL unit reject stale price: expected refusal: stale price' noctium test
mv "$tmp/working" Contract.lean
time isolated noctium test | tee "$tmp/test"
grep -F '3 passed, 0 failed' "$tmp/test"
grep -F 'PASS compiled circuit replay (21 calls)' "$tmp/test"
time isolated "$release/toolchain/bin/lake" build Contract
time isolated noctium compile Contract.lean
isolated noctium cost build/noctium | tee "$tmp/cost"
grep -F 'Price.reprice rows=' "$tmp/cost"
echo 'PASS relocated Noctium project'
cd "$clone"
NOCTIUM_RELEASE="$release" python3 -B tests/test_guide_examples.py TokenGuide -v
