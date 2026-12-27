# Noctium examples

Use the current authoring examples below. They import `Noctium.Frontend`, open
`Noctium`, and use `noctium_*` declarations.

| Example | What to read |
| --- | --- |
| [Bounded scalars](BoundedScalars.lean) | Private numeric inputs, inferred arithmetic bounds and a public ledger update. |
| [Disclosure](Disclosure.lean) | Explicit release of a private value or decision. |
| [Private claim](NoctiumPrivateClaim.lean) | Private witness inputs and calculations, approved public root/nullifier values, and a public replay-prevention map. |
| [Private state counter](PrivateStateCounter.lean) | A wallet-owned private cell, a typed untrusted callback, explicit proof conditions, a checked public ledger read and a staged private update. |
| [OpenZeppelin public supply](openzeppelin/PublicSupply.lean) | Checked 128-bit accounting. Public supply changes reveal the amount even when the input is marked private. |

A `private` circuit input is a witness value supplied by your application. It is
not a declaration of persisted private state. Contract ledger cells and maps are
public. Private application state and witness callbacks use the runtime's private
state lifecycle, described in the [typed witness guide](../docs/development/typed-witnesses.md).

Ordinary private calculations retain their private origin. `disclose(result)`
authorizes a public release of that result. An accepted proof reveals that its
declared relation holds. `assert` states a circuit constraint, so passing a
private assertion should not be described as revealing no information. The
readable witness source form uses `prove` for these acceptance conditions.

In the private state counter, `read private Wallet.saved as previous` accesses
wallet state. `stage Wallet.saved := next` records a pending update. Neither
operation publishes the value. An output derived from `next` requires
`disclose(next)`. The example instead returns an already-public expected value
and proves its relationship to the callback result. Acceptance reveals that
relationship. Here, `next = previous + 1` and `next = expected` reveal both
counter values from the public expected value. The example demonstrates private
storage and staged execution, with no counter-confidentiality claim. A private
cache does not authenticate a ledger balance or secret.

Compilation emits a source `.observations.json` alongside the circuit and witness
plan. It lists input visibility, private reads and stages, callback names,
authored proof conditions and explicit releases. It is a source review aid,
not a non-disclosure theorem or a verified bundle artifact. Contract ledger
activity, generated range checks, failures and timing require separate review.

## Import a separately built circuit

Run this in Bash from the repository root with Node.js on `PATH`. Before running
offline, use [elan](../CONTRIBUTING.md#development-checks) to install the pinned
Lean 4.35.0 toolchain with `elan toolchain install "$(cat lean-toolchain)"`.
The first command builds the Noctium CLI and frontend imports in a clean
checkout. The example uses fresh scratch under `build/experiments`.

```bash
(
  set -euo pipefail
  lake build noctium Noctium.Cli Noctium.Compiler Noctium.Frontend
  mkdir -p build/experiments
  scratch=$(mktemp -d "$PWD/build/experiments/imported-circuit.XXXXXXXX")
  trap 'rm -rf -- "$scratch"' EXIT
  mkdir -p "$scratch/imports"

  cat > "$scratch/imports/ImportedCircuitLibrary.lean" <<'LEAN'
import Noctium.Frontend
open scoped Noctium
namespace ImportedCircuitLibrary
noctium_circuit claimRelation where
  public value : Native
  output result : Native := value
end
noctium_circuit unusedRelation where
  public value : Native
  output result : Native := value
end
end ImportedCircuitLibrary
LEAN
  lake env lean --root="$scratch/imports" \
    -o "$scratch/imports/ImportedCircuitLibrary.olean" \
    "$scratch/imports/ImportedCircuitLibrary.lean"

  cat > "$scratch/imported.lean" <<'LEAN'
import ImportedCircuitLibrary
import Noctium.Frontend
open scoped Noctium
noctium_contract ImportedCircuitContract where
  cell total : Native
  entry claim uses ImportedCircuitLibrary.claimRelation where
    write total := result
  end
end
LEAN
  env LEAN_PATH="$scratch/imports:$PWD/.lake/build/lib/lean" \
    .lake/build/bin/noctium compile "$scratch/imported.lean" \
    --target profiles/midnight-ledger-10-zkir-4.0.0-rc.2-target.json \
    --output "$scratch/imported-output"
  test -f "$scratch/imported-output/ImportedCircuitLibrary.claimRelation.zkir"
  test -f "$scratch/imported-output/ImportedCircuitContract.claim.impact.json"
  test -f "$scratch/imported-output/ImportedCircuitContract.claim.zkir"
  test ! -e "$scratch/imported-output/ImportedCircuitLibrary.unusedRelation.zkir"
  test ! -e "$scratch/imported-output/ImportedCircuitLibrary.unusedRelation.impact.json"
  node - "$scratch/imported-output/noctium.json" <<'JS'
const fs = require('node:fs');
const manifest = JSON.parse(fs.readFileSync(process.argv[2], 'utf8'));
if (manifest.circuits.length !== 1 ||
    manifest.circuits[0].name !== 'ImportedCircuitLibrary.claimRelation' ||
    manifest.contracts[0].entrypoints[0].circuit !==
      'ImportedCircuitLibrary.claimRelation') {
  throw new Error('the imported circuit selection changed');
}
if (manifest.contracts[0].entrypoints[0].nativeCircuitQualified !== false ||
    manifest.deployable !== false) {
  throw new Error('imported source proof provenance was overstated');
}
JS

  cat > "$scratch/unresolved-imported.lean" <<'LEAN'
import ImportedCircuitLibrary
import Noctium.Frontend
open scoped Noctium
noctium_contract UnresolvedImportedCircuitContract where
  entry claim uses ImportedCircuitLibrary.missingRelation where
  end
end
LEAN
  if env LEAN_PATH="$scratch/imports:$PWD/.lake/build/lib/lean" \
    .lake/build/bin/noctium compile "$scratch/unresolved-imported.lean" \
    --output "$scratch/unresolved-imported-output" \
    > "$scratch/missing.log" 2>&1; then
    printf '%s\n' 'missing circuit unexpectedly compiled' >&2
    exit 1
  fi
  grep -F 'entrypoint requires a registered Noctium circuit' "$scratch/missing.log"
  test ! -e "$scratch/unresolved-imported-output"
)
```

The qualified `claimRelation` is selected by `ImportedCircuitContract.claim`.
The sibling `unusedRelation` stays out of the emitted circuit set. The failing
case uses an imported name without a registered Noctium circuit and leaves no
artifact directory. This source-only output is not a deployable bundle. This
workflow matches the [CLI regression](../tests/cli.sh).

## Historical qualified source

[PrivateClaim.lean](PrivateClaim.lean) retains its original technical spelling and
exact bytes because published proof and deployment records identify this source.
It is a historical qualification fixture. The current teaching copy above uses
Noctium names and explicit derived-value release, and does not inherit those
proof or deployment receipts. See the [actual-source proof guide](../docs/development/private-claim-proofs.md).
