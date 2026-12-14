#!/usr/bin/env bash
# Check the two actual source operations, their Lean claim scope, and one native intent.
set -euo pipefail
cd "$(dirname "$0")/../.."
repo="$PWD"
cache="$repo"
if [[ "$repo" == */build/worktrees/* ]]; then
  cache="$(cd "$repo/../../.." && pwd)"
fi
export CARGO_HOME="${CARGO_HOME:-$cache/build/toolchains/cargo}"
export RUSTUP_HOME="${RUSTUP_HOME:-$cache/build/toolchains/rustup}"
export CARGO_TARGET_DIR="${CARGO_TARGET_DIR:-$cache/runtime/target}"
export CARGO_NET_OFFLINE=true
export CARGO_PROFILE_TEST_DEBUG=0 CARGO_INCREMENTAL=0
export PATH="$CARGO_HOME/bin:$PATH"

mkdir -p build/experiments
scratch="$(mktemp -d "$PWD/build/experiments/eligibility-pair.XXXXXX")"
trap 'rm -rf -- "$scratch"' EXIT
mkdir -p "$scratch/examples" "$scratch/proofs" "$scratch/artifacts"
lake build Noctium.Cli Noctium.Compiler Noctium.Frontend Noctium.Semantics \
  Noctium.Verification.SourceEffects
export LEAN_PATH="$scratch:$(lake env printenv LEAN_PATH)"
lean -o "$scratch/examples/EligibilityEscrowComposition.olean" \
  examples/EligibilityEscrowComposition.lean
lean -D Elab.async=false -o "$scratch/proofs/EligibilityEscrowComposition.olean" \
  proofs/EligibilityEscrowComposition.lean
lean -D Elab.async=false -o "$scratch/proofs/EligibilityEscrowAuthenticated.olean" \
  proofs/EligibilityEscrowAuthenticated.lean
lean --run NoctiumMain.lean compile examples/EligibilityEscrowComposition.lean \
  --target profiles/midnight-ledger-9-zkir-3.2.1-target.json \
  --emit ledger --emit witness --output "$scratch/artifacts"
python3 - "$repo/examples/EligibilityEscrowComposition.lean" \
  "$scratch/EligibilityEscrowCompositionMutation.lean" <<'PY'
from pathlib import Path
import sys

source = Path(sys.argv[1]).read_text()
write = "    write credited := funded\n"
if source.count(write) != 1:
    raise SystemExit("credit mutation no longer names one source effect")
Path(sys.argv[2]).write_text(source.replace(write, "", 1))
PY
lean --run NoctiumMain.lean compile "$scratch/EligibilityEscrowCompositionMutation.lean" \
  --target profiles/midnight-ledger-9-zkir-3.2.1-target.json \
  --emit ledger --emit witness --output "$scratch/mutant"
export NOCTIUM_ELIGIBILITY_PAIR_DIR="$scratch/artifacts"
export NOCTIUM_ELIGIBILITY_MUTANT_DIR="$scratch/mutant"
cargo +1.100.0 test --offline --locked --manifest-path runtime/Cargo.toml \
  --no-default-features --features zkir-321 --test eligibility_escrow_composition \
  -- --ignored --exact --nocapture
