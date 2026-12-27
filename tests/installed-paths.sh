#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")/.."
if grep -nE 'runtime[/\\]target|examples/SharedPrice|python3|scripts/project_|/Users/|/home/' Noctium/Testing.lean Noctium/Installation.lean; then
  echo 'Checkout dependency in the installed library' >&2
  exit 1
fi
echo 'PASS installed library path lint'
if grep -nE 'python3|project_(authority|localnet)\.py' Noctium/Cli.lean scripts/project-{report,host,localnet}.ts scripts/project-{node,receipts}.mjs; then
  echo 'Python dependency in the installed project commands' >&2
  exit 1
fi
echo 'PASS installed project commands have no Python launcher'
