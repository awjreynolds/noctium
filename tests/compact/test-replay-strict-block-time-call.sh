#!/usr/bin/env bash
set -euo pipefail

repo_root=$(git rev-parse --show-toplevel)
replay="$repo_root/tests/compact/replay-strict-block-time-call.sh"
scratch=$(mktemp -d)
trap 'rm -rf "$scratch"' EXIT
mkdir -p "$scratch/main" "$scratch/runtime" "$scratch/path" "$scratch/explicit"
log="$scratch/calls.log"

cat > "$scratch/compactc" <<'SH'
#!/usr/bin/env bash
printf '%s\n' '0.36.1 (7fa3a117c 2026-11-11)'
SH
cat > "$scratch/path/lake" <<'SH'
#!/usr/bin/env bash
if [[ "$*" == 'env lean --version' ]]; then
  printf '%s\n' 'Lean (version 4.35.0, test)'
else
  printf 'lake:%s\n' "$*" >> "$STUB_LOG"
  exit 92
fi
SH
cat > "$scratch/path/node" <<'SH'
#!/usr/bin/env bash
exit 0
SH
cat > "$scratch/path/cargo" <<'SH'
#!/usr/bin/env bash
printf 'cargo:%s\n' "$0" >> "$STUB_LOG"
printf 'cargo %s (test)\n' "${STUB_CARGO_VERSION:-1.100.0}"
SH
cat > "$scratch/path/rustc" <<'SH'
#!/usr/bin/env bash
printf 'rustc:%s\n' "$0" >> "$STUB_LOG"
printf 'rustc %s (test)\n' "${STUB_RUSTC_VERSION:-1.100.0}"
SH
cp "$scratch/path/cargo" "$scratch/explicit/cargo"
cp "$scratch/path/rustc" "$scratch/explicit/rustc"
chmod +x "$scratch/compactc" "$scratch/path/"* "$scratch/explicit/"*

run_replay() {
  : > "$log"
  set +e
  env -u CARGO -u RUST_TOOLCHAIN_BIN \
    MAIN_CHECKOUT="$scratch/main" COMPACTC_0361="$scratch/compactc" \
    COMPACT_RUNTIME_0210="$scratch/runtime" STUB_LOG="$log" \
    PATH="$scratch/path:/usr/bin:/bin" "$@" \
    bash "$replay" > "$scratch/output" 2>&1
  status=$?
  set -e
}

run_replay
test "$status" -eq 92
grep -Fx "cargo:$scratch/path/cargo" "$log" > /dev/null
grep -Fx "rustc:$scratch/path/rustc" "$log" > /dev/null
grep -Fx 'lake:build noctium Noctium:shared' "$log" > /dev/null

run_replay CARGO="$scratch/explicit/cargo" RUST_TOOLCHAIN_BIN="$scratch/explicit"
test "$status" -eq 92
grep -Fx "cargo:$scratch/explicit/cargo" "$log" > /dev/null
grep -Fx "rustc:$scratch/explicit/rustc" "$log" > /dev/null

mv "$scratch/path/cargo" "$scratch/cargo-hidden"
mv "$scratch/path/rustc" "$scratch/rustc-hidden"
run_replay
test "$status" -eq 1
grep -F 'Pinned Rust 1.100.0 Cargo and rustc are required.' "$scratch/output" > /dev/null
test ! -s "$log"

mv "$scratch/cargo-hidden" "$scratch/path/cargo"
mv "$scratch/rustc-hidden" "$scratch/path/rustc"
for wrong_version in STUB_CARGO_VERSION=1.99.0 \
  STUB_CARGO_VERSION=1.100.0-nightly STUB_RUSTC_VERSION=1.100.0-nightly; do
  run_replay "$wrong_version"
  test "$status" -eq 1
  grep -F 'The selected Rust toolchain is not 1.100.0.' "$scratch/output" > /dev/null
  if grep -F 'lake:build' "$log" > /dev/null; then
    exit 1
  fi
done

printf '%s\n' 'Pinned PATH, explicit override, missing tools, and wrong version passed.'
