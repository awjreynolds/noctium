#!/usr/bin/env bash
set -euo pipefail
if [[ $# -ne 1 || $1 != /* || -e $1 || ! -d $(dirname "$1") ]]; then
  echo "usage: $0 /absolute/path/to/new-table.md" >&2
  exit 2
fi
table=$1
cd "$(dirname "${BASH_SOURCE[0]}")/../.."
source scripts/noctium-dev-env.sh
unset LEAN_PATH LEAN_SRC_PATH
mkdir -p build/experiments
scratch=$(mktemp -d "$PWD/build/experiments/entry-verdicts.XXXXXXXX")
trap 'rm -rf -- "${scratch:?}"' EXIT
profile=profiles/midnight-ledger-10-zkir-4.0.0-rc.2-target.json

python3 -B scripts/proofs/entry-verdicts.py sources >"$scratch/sources"
sources=()
while IFS= read -r -d '' source_file; do sources+=("$source_file"); done <"$scratch/sources"

lake build Noctium.Cli Noctium.Compiler Noctium.Frontend Noctium.Testing >&2
lake env lean --run NoctiumMain.lean compile examples/openzeppelin/ConfidentialToken.lean \
  --target "$profile" --emit ledger --emit witness --output "$scratch/token" >&2
export NOCTIUM_TOTAL_SUPPLY_FIXTURE_DIR="$scratch/token"
export NOCTIUM_PROOF_JOBS=${NOCTIUM_PROOF_JOBS-3}
proofs=()
while IFS= read -r module; do proofs+=("$module"); done < <(sed -n 's/^import //p' tests/EntryVerdicts.lean)
# shellcheck source=scripts/proofs/mint-source-closure.sh
source scripts/proofs/mint-source-closure.sh --proof-only "${proofs[@]}" \
  examples.openzeppelin.ConfidentialToken >&2
isolated_lean -D warningAsError=true -o "$scratch/oleans/EntryVerdicts.olean" \
  tests/EntryVerdicts.lean >&2

mkdir "$scratch/verdicts"
emit() {
  NOCTIUM_USE_LEAN_PATH=1 isolated_lean --run NoctiumMain.lean compile "$1" --target "$profile" \
    --emit ledger --emit witness --output "$2" >&2
}
judge() {
  local source_file=$1 work=$scratch/work-$2 module
  mkdir "$work"
  emit "$source_file" "$work/files"
  {
    echo 'import EntryVerdicts'
    if [[ -s $scratch/oleans/${source_file%.lean}.olean ]]; then
      module=${source_file%.lean}
      echo "import ${module//\//.}"
    else
      cat "$source_file"
    fi
    printf '\n#entry_verdicts "%s" "%s"\n' "$work/files" "$work/verdict"
  } >"$work/judge.lean"
  isolated_lean -D warningAsError=true "$work/judge.lean" >&2
  [[ -s $work/verdict ]] || {
    echo "no entry in $source_file" >&2
    return 1
  }
  mv "$work/verdict" "$scratch/verdicts/$2"
}
lane() {
  local index=$1
  while [[ $index -lt ${#sources[@]} ]]; do
    judge "${sources[index]}" "$index"
    index=$((index + NOCTIUM_PROOF_JOBS))
  done
}
lanes=()
first=0
while [[ $first -lt $NOCTIUM_PROOF_JOBS ]]; do
  lane "$first" &
  lanes+=("$!")
  first=$((first + 1))
done
failed=0
for process in "${lanes[@]}"; do wait "$process" || failed=1; done
[[ $failed == 0 && $(find "$scratch/verdicts" -type f | wc -l) -eq ${#sources[@]} ]]
unset LEAN_PATH
python3 -B scripts/proofs/entry-verdicts.py table "$scratch/verdicts" "$scratch/sources" \
  >"$scratch/table.md"
mv "$scratch/table.md" "$table"
