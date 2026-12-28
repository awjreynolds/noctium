#!/bin/sh
set -eu
[ "$#" -eq 0 ] || exit 2
cd "$(dirname "$0")/../tests/LocalnetToken"
noctium node start
noctium node status
noctium deploy --authority locked 3<<'INPUT'
{"cap_":"100","Wallet_nonce":"0"}
INPUT
noctium read
noctium call mint 3<<'INPUT'
{"recipient":"7","amount":"100","sequence":"1"}
INPUT
noctium read
noctium node stop
noctium node start
noctium node status
noctium read
noctium call transfer 3<<'INPUT'
{"sender":"7","recipient":"8","amount":"35","sequence":"2"}
INPUT
noctium read
noctium node stop
