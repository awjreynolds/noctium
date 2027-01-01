#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")/../.."
if [[ ${CI:-} != true || $(uname -s) != Linux ]]; then
  echo "This script installs a package. It runs only on a hosted Linux machine." >&2
  exit 2
fi
if ! command -v bwrap; then
  sudo apt-get update -q
  sudo apt-get install -q -y --no-install-recommends bubblewrap
fi
if [[ -e /proc/sys/kernel/apparmor_restrict_unprivileged_userns ]]; then
  sudo sysctl -w kernel.apparmor_restrict_unprivileged_userns=0
fi
bwrap --version
mkdir -p build/experiments
project=$(mktemp -d "$PWD/build/experiments/comparator-sandbox.XXXXXX")
trap 'rm -rf "$project"' EXIT
cp lean-toolchain "$project/"
cat > "$project/lakefile.toml" <<'TOML'
name = "sandbox"
[[lean_lib]]
name = "Challenge"
[[lean_lib]]
name = "Solution"
TOML
echo '{"version": "1.3.0", "packagesDir": ".lake/packages", "packages": [], "name": "sandbox", "lakeDir": ".lake"}' \
  > "$project/lake-manifest.json"
echo 'theorem two : 1 + 1 = 2 := by sorry' > "$project/Challenge.lean"
echo '{"challenge_module": "Challenge", "solution_module": "Solution", "theorem_names": ["two"],
  "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"]}' \
  > "$project/comparator.json"
compared() {
  echo "theorem two : 1 + 1 = 2 := $1" > "$project/Solution.lean"
  (cd "$project" && lake comparator --paranoid) 2>&1 | tee "$project/last"
}
compared rfl
if compared 'by sorry'; then
  echo "the comparator accepted an open proof" >&2
  exit 1
fi
grep -Fq "Illegal axiom detected: 'sorryAx'" "$project/last"
echo "The sandbox runs the comparator here, and an open proof is refused."
