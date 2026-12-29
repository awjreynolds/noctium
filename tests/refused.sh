#!/usr/bin/env bash

crash_reports="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)/crash-reports.txt"

refused() {
  local output=$1 errors=$2 status=0
  shift 2
  if [[ $output == "$errors" ]]; then
    "$@" >"$output" 2>&1 || status=$?
  else
    "$@" >"$output" 2>"$errors" || status=$?
  fi
  if [[ $status == 1 ]] && ! grep -Eqf "$crash_reports" "$output" "$errors"; then
    return 0
  fi
  cat "$output" "$errors" >&2
  echo "expected a refusal with exit code 1, got $status: $*" >&2
  return 1
}
