# Shared proof profile reports

`scripts/proofs/proof-profile-v1.py` defines a deterministic JSON and Markdown
report contract for checked proof roles. Each report binds one operation and
target profile to an exact set of roles. A role records its obligation,
policy, proof declaration, proposition, normalized proposition, kernel axioms,
and provenance. Provenance includes source, model, proof-export, target-profile,
and emitted artifact SHA-256 identities. Roles can carry separately expected
model and proof-export pins while sharing the same source and artifact pins.
Profiles that omit those role-specific expectations keep the original shared
provenance check.

The validator rejects missing, duplicate, unexpected, or crossed roles. It
checks every role's axiom list against the assumption list and checks that each
role provenance repeats the exact operation, profile, role identity, source,
model, proof-export, and artifact identities. Missing gates require a repair
action. JSON and Markdown render from the same validated in-memory report.
Outputs contain no timestamps or temporary paths.

## Generate reports

Run these commands from the repository root in bash or zsh. Each sources the
shared local toolchain and build-cache settings before running the report.

For BoundedScalars, run the fresh source and operation replay report:

```sh
source scripts/noctium-dev-env.sh
python3 scripts/proofs/report-bounded-scalars.py \
  --output-dir build/experiments/bounded-scalars-report
```

The directory contains the existing detailed `report.json` and `report.md`,
plus `proof-profile.json` and `proof-profile.md` from the shared contract.

For PrivateClaim, request the shared profile alongside the fresh source audit:

```sh
source scripts/noctium-dev-env.sh
python3 scripts/proofs/check-private-claim-audit.py --report \
  --proof-profile-output-dir build/experiments/private-claim-proof-profile
```

The command still prints its source audit JSON. The directory contains the
shared `proof-profile.json` and `proof-profile.md` pair. Both output commands
require an empty destination and write local generated evidence only.

## Scope and limits

The BoundedScalars profile includes the freshly replayed source functional and
privacy propositions, plus the generic relation soundness and completeness
propositions. Lean prints each operation proposition and its own axiom closure
during the fresh checker run. The checker pins the exact operation model and
proof-export digests, then verifies the exported wrappers against the named
roles. This only checks those generic relation roles. It does not establish
that native ZKIR or Impact execution preserves the source operation.

The profile marks native semantic preservation, Rust host and ABI behavior,
finalized ledger identity, and whole-compiler preservation as missing. Each
gate names the evidence needed for that specific operation. PrivateClaim also
marks independent review of its policy and public observer as missing.

Kernel axioms report the exact dependencies from fresh Lean output. A pinned
model digest establishes which declarations the replay checked. It does not
establish that the business policy or admitted preconditions received
independent review. Privacy remains limited to successful source outcomes
under the recorded precondition and observer. No host, proving, native, or
ledger claim follows from this report.

These scripts run locally. This increment does not add a GitHub Actions job or
change CI.
