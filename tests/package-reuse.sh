#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
source tests/refused.sh
unset LEAN_PATH
cli=.lake/build/bin/noctium
mkdir -p build/experiments
work=$(mktemp -d "$PWD/build/experiments/package.XXXXXXXX")
trap 'rm -rf -- "$work"' EXIT
shop="$work/Shop"
token="$shop/Token"
out="$work/result"
export GIT_CONFIG_COUNT=3 GIT_CONFIG_KEY_0=user.name GIT_CONFIG_VALUE_0=Fixture
export GIT_CONFIG_KEY_1=user.email GIT_CONFIG_VALUE_1=fixture@example.invalid
export GIT_CONFIG_KEY_2=commit.gpgsign GIT_CONFIG_VALUE_2=false
git init -q "$work/source"
cp examples/Token/{Contract.lean,Proof.lean,Proof.json,Tests.lean} "$work/source/"
git -C "$work/source" add .
git -C "$work/source" commit -qm initial
rev=$(git -C "$work/source" rev-parse HEAD)
git clone -q --bare "$work/source" "$work/token.git"
"$cli" new "$shop"
git clone -q "$work/token.git" "$token"
git -C "$token" checkout -q --detach "$rev"

pin_package() {
  printf '{"name":"Token","commit":"%s"}\n' "$1" > "$shop/Dependency.json"
}

reject_package() {
  refused "$out" "$out" "$cli" test "$shop"
  cat "$out"
  grep -Fq "package Token:" "$out"
  grep -Fq "$1" "$out"
}

commit_change() {
  git -C "$token" commit -qam changed
  pin_package "$(git -C "$token" rev-parse HEAD)"
}

pin_package "$rev"
awk '/^```lean$/ {show=1; next} /^```$/ {show=0} show' docs/guide/package.md > "$shop/Rules.lean"
"$cli" test "$shop" | tee "$out"
grep -Fq "PASS package Token at $rev and Rules.lean" "$out"
grep -Fq "'neverMoreThanHeld' depends on axioms:" "$out"
grep -Fq "PASS compiled circuit replay (" "$out"

git -C "$token" commit -qm moved --allow-empty
reject_package "expected commit $rev"
git -C "$token" checkout -q --detach "$rev"
printf '\n' >> "$token/Contract.lean"
reject_package "Contract.lean differs from commit"
commit_change
reject_package "Contract.lean differs from the source recorded in Proof.json"

git -C "$token" checkout -q --detach "$rev"
sed 's/"0.1.0"/"999.0.0"/' examples/Token/Proof.json > "$token/Proof.json"
commit_change
reject_package "requires Noctium 999.0.0"

git -C "$token" checkout -q --detach "$rev"
printf '\ntheorem unfinished : False := by sorry\n' >> "$token/Proof.lean"
commit_change
reject_package "depends on sorryAx"

git -C "$token" checkout -q --detach "$rev"
printf '\naxiom guessed : False\ntheorem trusted : False := guessed\n' >> "$token/Proof.lean"
commit_change
reject_package "depends on guessed"

git -C "$token" checkout -q --detach "$rev"
pin_package "$rev"
printf '\ntheorem unfinished : False := by sorry\n' >> "$shop/Rules.lean"
reject_package "Rules.lean declaration unfinished depends on sorryAx"
echo "PASS package reuse and refusals"

printf 'import Lib\n' > "$work/Missing.lean"
refused "$out" "$out" "$cli" check "$work/Missing.lean"
grep -F "write 'import Proof' in Rules.lean" "$out"
cat > "$work/Lib.lean" <<'LEAN'
import Noctium
open scoped Noctium

/-- Compares two numbers. -/
noctium_function smaller(a : UInt 8, b : UInt 16) : Bool where
  return a < b
end

noctium_witness_circuit compare with smaller where
  public a : UInt 8
  public b : UInt 16
  assert smaller(a, b), "expected a smaller left operand"
end

run_cmd do
  let some text ← Lean.findDocString? (← Lean.getEnv) ``smaller | throwError "missing description"
  unless text.trimAscii.toString == "Compares two numbers." do throwError "wrong description"
LEAN
"$cli" check "$work/Lib.lean"
echo "PASS missing import and shared function description"
