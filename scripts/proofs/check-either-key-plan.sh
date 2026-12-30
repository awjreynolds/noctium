#!/usr/bin/env bash
set -euo pipefail
kernel=0
if [[ ${1:-} == --kernel ]]; then
  kernel=1
  shift
fi
if [[ $# != 0 ]]; then
  echo "usage: $0 [--kernel]" >&2
  exit 2
fi
cd "$(dirname "${BASH_SOURCE[0]}")/../.."
source scripts/noctium-dev-env.sh
source tests/refused.sh
unset LEAN_PATH LEAN_SRC_PATH
mkdir -p build/experiments
scratch=$(mktemp -d "$PWD/build/experiments/either-key-plan.XXXXXXXX")
trap 'rm -rf -- "${scratch:?}"' EXIT
export EITHER_KEY_PLANS="$scratch/plans" LEAN_NUM_THREADS=1 NOCTIUM_PROOF_JOBS=4
profile=profiles/midnight-ledger-10-zkir-4.0.0-rc.2-target.json

measured() {
  python3 -B - "$@" <<'PY'
import resource, subprocess, sys, time
start = time.monotonic()
result = subprocess.run(sys.argv[2:])
peak = resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss
peak = peak if sys.platform == "darwin" else peak * 1024
print(f"MEASURED {sys.argv[1]}: {time.monotonic() - start:.1f} s, {peak / 1e9:.2f} GB", flush=True)
sys.exit(result.returncode)
PY
}

lake build noctium >&2
emit() {
  lake env lean --run NoctiumMain.lean compile "$1" --target "$profile" \
    --emit ledger --emit witness --output "$2" >&2
}
emit examples/EitherKey/Contract.lean "$EITHER_KEY_PLANS"
emit tests/EitherKeyBlind/Contract.lean "$EITHER_KEY_PLANS/other"
plan="$EITHER_KEY_PLANS/EitherKey.stop.impact.json"
python3 -B -c 'import hashlib, pathlib, sys
print("SHA-256", hashlib.sha256(pathlib.Path(sys.argv[1]).read_bytes()).hexdigest(), "EitherKey.stop.impact.json")' "$plan"

if [[ $kernel == 1 ]]; then
  # shellcheck source=scripts/proofs/mint-source-closure.sh
  source scripts/proofs/mint-source-closure.sh --proof-only proofs.EmittedPlan \
    examples.EitherKey.Contract proofs.EffectCallKernel >&2
else
  # shellcheck source=scripts/proofs/mint-source-closure.sh
  source scripts/proofs/mint-source-closure.sh --proof-only proofs.EmittedPlan \
    examples.EitherKey.Contract >&2
fi
export LEAN_PATH="$scratch/oleans:$base_lean_path"
mkdir -p "$scratch/oleans/tests/EitherKeyBlind"
lean -D warningAsError=true -o "$scratch/oleans/tests/EitherKeyBlind/Contract.olean" \
  tests/EitherKeyBlind/Contract.lean
mkdir -p "$scratch/oleans/tests/EitherKey"
measured comparison lean -D warningAsError=true \
  -o "$scratch/oleans/tests/EitherKey/PlanRefusals.olean" tests/EitherKey/PlanRefusals.lean

if [[ $kernel == 0 ]]; then
  echo "comparison only. Pass --kernel for the theorem"
  exit
fi
measured theorem lean -D warningAsError=true -o "$scratch/oleans/proofs/EitherKeyPlan.olean" \
  proofs/EitherKeyPlan.lean
measured fields lean -D warningAsError=true tests/EitherKey/PlanFields.lean
mismatch=' error: (kernel) application type mismatch'
for fault in slot code missing order other; do
  refusal="$mismatch
 error: unapproved axiom EitherKeyPlan.same_meaning"
  if [[ $fault == other ]]; then
    refusal="$mismatch
$mismatch
 error: unapproved axiom EitherKeyPlan.other_fields"
  fi
  refused "$scratch/$fault.log" "$scratch/$fault.log" env EITHER_KEY_PLANS="$scratch/plans/$fault" \
    lean -D warningAsError=true proofs/EitherKeyPlan.lean
  if [[ $(grep -o ' error: .*' "$scratch/$fault.log") != "$refusal" ]]; then
    cat "$scratch/$fault.log" >&2
    exit 1
  fi
  echo "KERNEL REFUSED $fault"
done
