#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
source tests/refused.sh
cli="$PWD/.lake/build/bin/noctium"
scratch="$(mktemp -d)"
trap 'rm -rf "$scratch"' EXIT

lake env lean tests/disclosure/fresh-opening.lean

reject() {
  local name="$1"
  local fragment="$2"
  shift 2
  refused "$scratch/$name-error" "$scratch/$name-error" \
    "$cli" compile "$scratch/$name.lean" --output "$scratch/$name-output" "$@"
  grep -F "$fragment" "$scratch/$name-error" > /dev/null
  test ! -e "$scratch/$name-output"
}

cat > "$scratch/private-data.lean" <<'LEAN'
import Noctium.Frontend
open scoped Noctium
noctium_circuit unauthorized where
  private secret : Native
  output result : Native := secret
end
LEAN
reject private-data "undisclosed private parameter 'secret'"
grep -F 'private-data.lean:4:3' "$scratch/private-data-error" > /dev/null
grep -F 'private-data.lean:5:3' "$scratch/private-data-error" > /dev/null

cat > "$scratch/private-hash.lean" <<'LEAN'
import Noctium.Frontend
open scoped Noctium
noctium_circuit unauthorized where
  private secret : Native
  output digest : Native := poseidon2(1, secret, 0)
end
LEAN
reject private-hash "public output 'digest'"

for kind in persistent transient; do
  ty=Bytes32
  if [[ "$kind" == transient ]]; then ty=Native; fi
  cat > "$scratch/$kind-missing-lane.lean" <<LEAN
import Noctium.Frontend
open scoped Noctium
private def schema : Noctium.Types.CompositeEnv := {}
private def pair : Noctium.Types.CompositeType := .vector 2 (.scalar (.uint 65535))
noctium_circuit missingLane where
  private first : UInt 16
  private opening : $ty
  output digest : $ty := assumeFreshOpening(${kind}CommitFab(schema, pair, opening, [first]))
end
LEAN
  reject "$kind-missing-lane" "mixed FAB field count is outside the source limit or differs from its layout"
done

event_source=tests/disclosure/authorized-event-guard.lean
sed 's/when disclose(active)/when active/' "$event_source" > "$scratch/private-event-guard.lean"
reject private-event-guard "undisclosed private control"
grep -F 'public contract event' "$scratch/private-event-guard-error" > /dev/null
sed 's/nullifier := disclose(nullifier)/nullifier := nullifier/' "$event_source" > "$scratch/private-event-payload.lean"
reject private-event-payload "undisclosed private parameter 'nullifier'"
grep -F 'public contract event' "$scratch/private-event-payload-error" > /dev/null
"$cli" compile "$event_source" --target profiles/midnight-ledger-10-zkir-4.0.0-rc.2-target.json \
  --emit ledger --output "$scratch/authorized-event-guard"

sed 's/\.branch (\.disclose {} (\.ref "outer"))/\.branch (\.ref "outer")/' \
  tests/GuardedLedgerLocalnet.lean > "$scratch/private-nested-ledger-guard.lean"
reject private-nested-ledger-guard "undisclosed private control from parameter 'outer'"

sed 's/\.branch (\.disclose {} (\.ref "enabled"))/\.branch (.ref "enabled")/' \
  tests/FiniteRangeWitness.lean > "$scratch/private-ledger-loop.lean"
reject private-ledger-loop "undisclosed private control from parameter 'enabled'"

cat > "$scratch/private-predicate.lean" <<'LEAN'
import Noctium.Frontend
open scoped Noctium
noctium_circuit unauthorized where
  private flag : Bool
  output result : Native := select(flag, 1, 0)
end
LEAN
reject private-predicate "undisclosed private parameter 'flag'"

cat > "$scratch/payload-only.lean" <<'LEAN'
import Noctium.Frontend
open scoped Noctium
noctium_circuit unauthorized where
  private flag : Bool
  output result : Native := select(flag, disclose(1), 0)
end
LEAN
reject payload-only "undisclosed private parameter 'flag'"

cat > "$scratch/unrelated-release.lean" <<'LEAN'
import Noctium.Frontend
open scoped Noctium
noctium_circuit unauthorized where
  private flag : Bool
  let released : Bool := disclose(flag)
  output first : Native := select(released, 1, 0)
  output second : Native := select(flag, 1, 0)
end
LEAN
reject unrelated-release "public output 'second'"

claim_source=examples/NoctiumPrivateClaim.lean
claim_target=profiles/midnight-ledger-10-zkir-4.0.0-rc.2-target.json
"$cli" compile "$claim_source" --target "$claim_target" --emit ledger --output "$scratch/released-claim"
test -s "$scratch/released-claim/NoctiumExamples.PrivateClaim.claim.zkir"
test -s "$scratch/released-claim/NoctiumExamples.PrivateClaim.claim.impact.json"
# The release in the equality assertion does not authorize the output.
sed 's/output nullifier : Native := disclose(computedNullifier)/output nullifier : Native := computedNullifier/' \
  "$claim_source" > "$scratch/assertion-only-claim.lean"
reject assertion-only-claim "undisclosed private parameter 'secret'" --target "$claim_target" --emit ledger
grep -F "public output 'nullifier'" "$scratch/assertion-only-claim-error" > /dev/null

cat > "$scratch/private-query.lean" <<'LEAN'
import Noctium.Frontend
open scoped Noctium
noctium_circuit localRelation where
  private key : Native
end
noctium_contract unauthorized where
  map values : Native => Bool
  entry apply uses localRelation where
    assert missing(values[key]), "key already used"
  end
end
LEAN
reject private-query "public map query path 'values'"

cat > "$scratch/private-write.lean" <<'LEAN'
import Noctium.Frontend
open scoped Noctium
noctium_circuit localRelation where
  private flag : Bool
end
noctium_contract unauthorized where
  cell value : Native
  entry apply uses localRelation where
    write value := select(flag, disclose(1), 0)
  end
end
LEAN
reject private-write "public cell write 'value'"

cat > "$scratch/unsupported-guard.lean" <<'LEAN'
import Noctium.Frontend
open scoped Noctium
noctium_circuit localRelation where
  private flag : Bool
end
noctium_contract unsupported where
  cell value : Native
  entry apply uses localRelation where
    if flag then
      write value := 1
    end
  end
end
LEAN
reject unsupported-guard 'error:'

"$cli" compile examples/Disclosure.lean --output "$scratch/authorized"
node --input-type=module - "$scratch/authorized" <<'JS'
import {readFileSync,readdirSync} from 'node:fs';
import {join} from 'node:path';
import {ok,deepStrictEqual} from 'node:assert/strict';
const directory=process.argv[2];
for(const file of readdirSync(directory))ok(!readFileSync(join(directory,file),'utf8').includes('disclose'));
const metadata=JSON.parse(readFileSync(join(directory,'noctium.json')));
deepStrictEqual(metadata.circuits.length,2);
deepStrictEqual(metadata.circuits[0].outputs[0].expression,{tag:'reference',name:'secret'});
JS
echo 'Disclosure CLI rejection and authorization checks passed'
bash tests/public-check.sh
bash tests/public-plans.sh
python3 -B tests/public-completeness.py
