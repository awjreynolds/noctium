#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
mkdir -p build/experiments
scratch="$(mktemp -d "$PWD/build/experiments/public-plans.XXXXXXXX")"
trap 'rm -rf "$scratch"' EXIT
mkdir -p "$scratch/tests/disclosure" "$scratch/examples/openzeppelin"
lake env lean -o "$scratch/tests/disclosure/PublicPlans.olean" tests/disclosure/PublicPlans.lean
lake env lean -o "$scratch/examples/openzeppelin/ConfidentialToken.olean" examples/openzeppelin/ConfidentialToken.lean
export NOCTIUM_USE_LEAN_PATH=1
LEAN_PATH="$scratch:$(lake env printenv LEAN_PATH)"
export LEAN_PATH
while IFS= read -r file; do
  export PUBLIC_PLANS="$scratch/plans/$file"
  .lake/build/bin/noctium compile "$file" --output "$PUBLIC_PLANS"
  if [[ -n "${PUBLIC_BASELINE:-}" ]]; then diff -rq "$PUBLIC_BASELINE/$file" "$PUBLIC_PLANS"; fi
  {
    printf 'import tests.disclosure.PublicPlans '
    cat "$file"
    printf '\n#compare_public_plans\n'
  } | lean -D Elab.async=false --stdin "$file" > "$scratch/log" || { cat "$scratch/log"; exit 1; }
  grep -E '^(public plan |refused )' "$scratch/log"
  test "$(grep -c '^public plan ' "$scratch/log")" -eq "$(find "$PUBLIC_PLANS" -name '*.impact.json' | wc -l)"
done < <(git grep -l '^noctium_contract ' -- 'examples/*.lean')
