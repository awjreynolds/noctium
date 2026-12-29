#!/usr/bin/env bash
set -eo pipefail
cd "$(dirname "$0")/.."
source scripts/noctium-dev-env.sh
set -u

version=1.100.0
rustc=$(rustup which --toolchain "$version" rustc)
host=$("$rustc" -vV | sed -n 's/^host: //p')
case "$host" in
  aarch64-apple-darwin) digest=fb57f639b5b9bcf1262df1ff81bcfc9e44338fbc729b0d5aad531b96493d6391 ;;
  x86_64-apple-darwin) digest=872a576dca1854cd01a84f9516cd095e12f8679a00b434ba27cf81ac0ef4bba9 ;;
  aarch64-unknown-linux-gnu) digest=941f71acaf2a181d66776b3b889b72d64a90cc405b8f6c41a4b5ac8cd99a36b1 ;;
  x86_64-unknown-linux-gnu) digest=0d18df3bff6c852ef8243727fed075ecb33dbf93b8ab8c138c2f45e3f270102a ;;
  *) echo "No pinned Clippy component for $host" >&2; exit 1 ;;
esac

mkdir -p build/experiments
scratch=$(mktemp -d "$PWD/build/experiments/clippy.XXXXXXXX")
trap 'rm -rf "$scratch"' EXIT
component=clippy-$version-$host
archive=$scratch/component.tar.xz
if [[ -n ${NOCTIUM_CLIPPY_ARCHIVE:-} ]]; then
  cp "$NOCTIUM_CLIPPY_ARCHIVE" "$archive"
else
  curl -fsS "https://static.rust-lang.org/dist/2026-11-12/$component.tar.xz" -o "$archive"
fi
(cd "$scratch" && printf '%s  component.tar.xz\n' "$digest" | shasum -a 256 -c -)
tar -xf "$archive" -C "$scratch" "$component/clippy-preview/bin"
prefix=$("$rustc" --print sysroot)
case "$host" in
  *-apple-darwin) cp -cR "$prefix" "$scratch/rust" ;;
  *) cp -a --reflink=auto "$prefix" "$scratch/rust" ;;
esac
cp -f "$scratch/$component/clippy-preview/bin/"{cargo-clippy,clippy-driver} "$scratch/rust/bin/"
export PATH="$scratch/rust/bin:$PATH"
cd runtime
cargo clippy --workspace --all-targets --all-features --locked -- -D warnings
