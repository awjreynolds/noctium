#!/usr/bin/env bash
set -euo pipefail

repo_root=$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)
bin="$repo_root/.lake/build/bin/noctium"
test -x "$bin"
mkdir -p "$repo_root/build/experiments"
scratch=$(mktemp -d "$repo_root/build/experiments/2177-cli-help.XXXXXXXX")
trap 'rm -rf -- "$scratch"' EXIT
mkdir "$scratch/empty"
cd "$scratch/empty"

for command in check compile; do
  for flag in -h --help; do
    output="$scratch/$command-$flag.out"
    "$bin" "$command" "$flag" > "$output" 2>&1
    grep -Fq "Usage: noctium $command <file>" "$output"
    grep -Fq 'Options:' "$output"
    grep -Fq -- '--target <manifest>' "$output"
    if grep -Fq 'noctium: error:' "$output"; then
      printf 'Unexpected error in %s %s help.\n' "$command" "$flag" >&2
      exit 1
    fi
  done
  cmp "$scratch/$command--h.out" "$scratch/$command---help.out"
  if "$bin" "$command" > "$scratch/$command-bare.out" 2>&1; then
    printf 'Bare %s unexpectedly succeeded.\n' "$command" >&2
    exit 1
  fi
  grep -Fq 'expected a source path' "$scratch/$command-bare.out"
done

for option in --emit --bindings --dedup-range-checks --ledger-read-bound --output; do
  grep -Fq -- "$option" "$scratch/compile--h.out"
done
if grep -Fq -- '--emit' "$scratch/check--h.out"; then
  printf '%s\n' 'Check help included compile-only options.' >&2
  exit 1
fi

"$bin" --help > "$scratch/global.out" 2>&1
grep -Fq 'Usage: noctium --version' "$scratch/global.out"
"$bin" --version > "$scratch/version.out" 2>&1
grep -Eq '^Noctium [0-9]+\.[0-9]+\.[0-9]+ \(Lean ' "$scratch/version.out"
if "$bin" unknown-command > "$scratch/unknown.out" 2>&1; then
  printf '%s\n' 'Unknown command unexpectedly succeeded.' >&2
  exit 1
fi
grep -Fq "unknown command 'unknown-command'" "$scratch/unknown.out"
test -z "$(find . -mindepth 1 -print -quit)"
printf '%s\n' 'Command help succeeds before source and target lookup; rejection and global controls pass.'
