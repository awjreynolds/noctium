#!/usr/bin/env bash
set -euo pipefail

usage() {
  echo "usage: $0 {bounded-witness|readable-disclosure|source-target-compatibility}" >&2
  exit 2
}

[[ $# -eq 1 ]] || usage
CDPATH='' cd -- "$(dirname -- "$0")/.."

case "$1" in
  bounded-witness)
    lake build Noctium.Witness.StageErasure Noctium.Witness.RecordReplay \
      Noctium.Witness.Semantics.BoundaryExamples
    lake env lean tests/WitnessSemantics.lean
    ;;
  readable-disclosure)
    bash tests/private-authoring-cli.sh
    bash tests/disclosure-cli.sh
    ;;
  source-target-compatibility)
    bash tests/source-target-requirement.sh
    bash tests/source-api-requirement.sh
    ;;
  *) usage ;;
esac
