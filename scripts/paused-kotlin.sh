#!/usr/bin/env bash
set -euo pipefail
scratch=$(mktemp -d "${RUNNER_TEMP:-/tmp}/noctium-kotlin-bridge.XXXXXX")
trap 'rm -rf "$scratch"' EXIT
curl --fail --location --retry 3 --retry-all-errors --silent --show-error \
  https://github.com/JetBrains/kotlin/releases/download/v1.9.24/kotlin-compiler-1.9.24.zip \
  --output "$scratch/kotlin.zip"
curl --fail --location --retry 3 --retry-all-errors --silent --show-error \
  https://repo1.maven.org/maven2/org/json/json/20250517/json-20250517.jar \
  --output "$scratch/json.jar"
printf '%s  %s\n' \
  eb7b68e01029fa67bc8d060ee54c12018f2c60ddc438cf21db14517229aa693b "$scratch/kotlin.zip" \
  3ea61b2a06e31edf1c91134fe9106b0ebb16628be169f3db75bc7a2b06b45796 "$scratch/json.jar" \
  | sha256sum --check --status
unzip -q "$scratch/kotlin.zip" -d "$scratch"
CC=clang JAVA_HOME="$JAVA_HOME_21_X64" KOTLIN_HOME="$scratch/kotlinc" \
  NOCTIUM_ORG_JSON_JAR="$scratch/json.jar" bash sdk/bridge/check-kotlin.sh
