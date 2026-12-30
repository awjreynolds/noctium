#!/usr/bin/env bash
set -euo pipefail
cd "${1:?usage: $0 DIRECTORY}"
rules=(--workspace --all-features --locked)
cargo clippy "${rules[@]}" --lib --bins -- -D warnings
cargo clippy "${rules[@]}" --all-targets -- -D warnings -A clippy::too_many_lines
