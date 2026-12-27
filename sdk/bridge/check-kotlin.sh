#!/usr/bin/env bash
# Check the Kotlin development transaction bridge and its JNI layer on a desktop JVM.
# Needs a JDK, Kotlin and org.json 20250517, which Android supplies on a device.
# No Rust build, key, proof or network.
set -euo pipefail
bridge="$(cd "$(dirname "$0")" && pwd)"
repo="$(cd "$bridge/../.." && pwd)"
android="$repo/sdk/android"
java_home="${JAVA_HOME:?Set JAVA_HOME to a JDK}"
kotlin="${KOTLIN_HOME:?Set KOTLIN_HOME to the Kotlin compiler}"
json="${NOCTIUM_ORG_JSON_JAR:?Set NOCTIUM_ORG_JSON_JAR to org.json 20250517}"
expected=3ea61b2a06e31edf1c91134fe9106b0ebb16628be169f3db75bc7a2b06b45796
actual="$(shasum -a 256 "$json" | cut -d' ' -f1)"
if [[ "$actual" != "$expected" ]]; then
  echo "NOCTIUM_ORG_JSON_JAR is not the pinned org.json release" >&2
  exit 2
fi
mkdir -p "$repo/build/experiments"
work="$(mktemp -d "$repo/build/experiments/kotlin-bridge.XXXXXX")"
trap 'rm -rf -- "$work"' EXIT
bash "$bridge/build-fake.sh" "$work"
case "$(uname -s)" in
  Darwin) platform=darwin library=libnoctium_jni.dylib ;;
  *) platform=linux library=libnoctium_jni.so ;;
esac
"${CC:-cc}" -std=c11 -Wall -Wextra -Werror -fPIC -shared -DNOCTIUM_LOCALNET \
  -I "$repo/runtime/include" -I "$java_home/include" -I "$java_home/include/$platform" \
  "$android/noctium_jni.c" "$bridge/fake_client_jni.c" "$work/fake_client.o" "$work/unused.o" \
  -o "$work/$library"
"$kotlin/bin/kotlinc" "$android"/{WitnessSession,NativeWitness,DevelopmentTransaction}.kt \
  "$bridge/BridgeCheck.kt" -Werror -jvm-target 1.8 -classpath "$json" -d "$work/check.jar"
"$java_home/bin/java" -Djava.library.path="$work" \
  -classpath "$work/check.jar:$json:$kotlin/lib/kotlin-stdlib.jar" \
  org.noctium.sdk.BridgeCheckKt "$bridge/refusals.json"
