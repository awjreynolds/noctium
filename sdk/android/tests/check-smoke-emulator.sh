#!/usr/bin/env bash
set -euo pipefail

if [[ $# -ne 1 || -z $1 ]]; then
  printf 'usage: %s EMULATOR_SERIAL\n' "${0##*/}" >&2
  exit 2
fi

serial=$1
adb_bin=${ADB:-adb}

fail() {
  printf 'Android smoke emulator preflight: %s\n' "$1" >&2
  exit 1
}

state=$("$adb_bin" -s "$serial" get-state 2>/dev/null) || fail 'selected device is unavailable'
[[ $state == device ]] || fail "selected device is $state"

getprop() {
  "$adb_bin" -s "$serial" shell getprop "$1" 2>/dev/null | tr -d '\r'
}

emulator=$(getprop ro.kernel.qemu) || fail 'emulator identity query failed'
[[ $emulator == 1 ]] || fail 'selected device is not an emulator'

boot=$(getprop sys.boot_completed) || fail 'boot status query failed'
[[ $boot == 1 ]] || fail 'selected emulator has not completed boot'

api=$(getprop ro.build.version.sdk) || fail 'Android API query failed'
[[ $api == 35 ]] || fail "selected emulator has Android API $api, expected 35"

abi=$(getprop ro.product.cpu.abi) || fail 'CPU ABI query failed'
[[ $abi == arm64-v8a ]] || fail "selected emulator has ABI $abi, expected arm64-v8a"

printf 'serial=%s api=%s abi=%s\n' "$serial" "$api" "$abi"
