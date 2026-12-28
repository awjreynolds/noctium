#!/bin/sh
set -eu
[ "$#" -eq 0 ] || exit 2
cd "$(dirname "$0")/../tests/LocalnetToken"
noctium node start
noctium node status
printf '%s\n' '{"cap_":"100","Wallet_nonce":"0"}' | noctium deploy --authority locked 3<&0 </dev/tty
noctium read
printf '%s\n' '{"recipient":"7","amount":"100","sequence":"1"}' | noctium call mint 3<&0 </dev/tty
noctium read
noctium node stop
noctium node start
noctium node status
noctium read
printf '%s\n' '{"sender":"7","recipient":"8","amount":"35","sequence":"2"}' | noctium call transfer 3<&0 </dev/tty
noctium read
noctium node stop
