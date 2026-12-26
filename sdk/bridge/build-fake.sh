#!/usr/bin/env bash
# Build the scripted client and abort on every other native function the headers declare.
#   build-fake.sh OUTPUT_DIRECTORY
set -euo pipefail
bridge="$(cd "$(dirname "$0")" && pwd)"
include="$bridge/../../runtime/include"
output=$1
cc=${CC:-cc}
functions() { grep -hoE '\bnoctium_[a-z0-9_]+\(' "$@" | tr -d '(' | sort -u; }
"$cc" -std=c11 -Wall -Wextra -Werror -fPIC -I "$include" \
  -c "$bridge/fake_client.c" -o "$output/fake_client.o"
{
  echo '#include <stdlib.h>'
  comm -23 <(functions "$include"/noctium_{control,native}.h) <(functions "$bridge/fake_client.c") |
    sed 's/.*/void &(void) { abort(); }/'
} > "$output/unused.c"
"$cc" -std=c11 -fPIC -c "$output/unused.c" -o "$output/unused.o"
