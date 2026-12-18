#!/usr/bin/env bash
set -euo pipefail

node_include="${NODE_INCLUDE:-$(node -p 'process.execPath.replace(/\/bin\/node$/, "/include/node")')}"
repo="$(cd "$(dirname "$0")/../.." && pwd)"
output="${1:-$repo/build/node-sdk/noctium_node.node}"
mkdir -p "$(dirname "$output")"
case "$(uname -s)" in
  # The default Mach-O install name embeds the absolute staging path.
  Darwin) link=(-undefined dynamic_lookup -Wl,-install_name,@rpath/noctium_node.node) ;;
  Linux) link=(-ldl) ;;
  *) echo "Unsupported Node addon build host" >&2; exit 2 ;;
esac
"${CXX:-c++}" -std=c++17 -O2 -fPIC -shared -Wall -Wextra -Werror \
  -DNODE_GYP_MODULE_NAME=noctium_node \
  -I "$node_include" -I "$repo/runtime/include" \
  "$repo/sdk/node/native.cc" "${link[@]}" -o "$output"
printf '%s\n' "$output"
