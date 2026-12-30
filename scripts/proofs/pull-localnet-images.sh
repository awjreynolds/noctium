#!/usr/bin/env bash
# Pull the two pinned images of the local node on a hosted Linux machine, and check the node.
# The pinned genesis belongs to the arm64 variant of the node, so QEMU runs it on other machines.
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")/../.."
if [[ ${CI:-} != true || $(uname -s) != Linux ]]; then
  echo "This script installs a package. It runs only on a hosted Linux machine." >&2
  exit 2
fi
node=$1
relay=$2
if [[ $(uname -m) != aarch64 ]]; then
  sudo apt-get update -q
  sudo apt-get install -q -y --no-install-recommends qemu-user-static
  sudo systemctl restart systemd-binfmt
  grep -q '^enabled$' /proc/sys/fs/binfmt_misc/qemu-aarch64
fi
docker pull --quiet --platform=linux/arm64 "$node"
[[ $(docker image inspect --format '{{.Architecture}}' "$node") == arm64 ]]
docker pull --quiet "$relay"
python3 -B scripts/check-development-node.py
