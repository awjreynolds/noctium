# Shared proof profile reports

The [public mint summary](mint-proof.md#save-and-review-a-public-mint-report)
uses a separate schema, `noctium-mint-assurance-v1`. Its replay evidence
supports bounded claims. A shared proof profile also requires declaration
exports, proposition identities and axiom provenance for each role.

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

## ConfidentialToken.mint kernel replay

The mint profile checks four statements. Each statement definition serves
as its own policy. The exported propositions include the premises below.

| Role | Starting evidence | Result |
| --- | --- | --- |
| Source | Successful entrypoint execution | Source mint postconditions |
| Credit | Encrypted balance, key and group model | Recipient credit equals the supply increase |
| Processor | Checked artifact, admitted typed execution and ledger reads | Source execution and recipient credit |
| Packed | Decoded artifact, tagged execution, bounded initial memory, oracle laws and account, caller and preview premises | Checked public statement and atomic caller and mint transition |

The [packed theorem](mint-proof.md#one-accepted-processor-run) uses a Lean
model of VM execution. The kernel checks its proof under the listed
premises. The [Rust coordinate question](mint-proof.md#jubjub-points)
remains open.

From the repository root, use Python 3.11 or newer and the pinned Lean toolchain.
The local statement export for this revision has SHA-256
`294ff25bb3eae2e4e5ee5a67525e37669f8622bc57d2e754ea4b48d35c40499c`.
Reviewers should inspect the model independently before accepting a pin.
To produce the model for review, use a new file. The export is about 62 MiB.

```bash
export NOCTIUM_PROOF_JOBS=4
bash scripts/proofs/replay-mint-proof-profile.sh --export-model build/experiments/mint-model.ndjson
```

Supply the approved digest separately as `trusted_sha256`. The replay rebuilds
the model, checks its digest, exports the four proofs and compares
each theorem type with the corresponding model definition in a fresh kernel.
The checker walks each proof's dependency closure for axioms. It also checks
fresh compiler output and the artifact substitution controls.

```bash
bash scripts/proofs/replay-mint-proof-profile.sh --trusted-model-sha256 "$trusted_sha256" build/experiments/mint-kernel-profile
python3 -B scripts/proofs/verify-proof-profile.py --operation OpenZeppelinPort.ConfidentialToken.mint --report-dir build/experiments/mint-kernel-profile --check-record
```

Only the JSON and Markdown reports persist after a replay. Remove the optional
model export after review. The offline check compares report bytes, source and
target identities. The runtime and independent review gates stay open.
Use the [funded replay](mint-proof.md#save-and-review-a-public-mint-report)
for ledger evidence.

To run small rejection checks after the build, source
`scripts/noctium-dev-env.sh` and run
`lake env python3 -B scripts/proofs/test-mint-proof-profile.py`.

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

## Review saved reports offline

Use a trusted checkout. The verifier pins the exact JSON and Markdown bytes
for each operation before reading claims. It checks both renderings, the target
profile, listed Lean sources, the PrivateClaim model pin and the BoundedScalars
receipt where referenced. A changed report needs fresh replay and independent
review before updating the pins. Never take replacement hashes from a submitted
report alone.

```sh
private=build/experiments/private-claim-proof-profile
bounded=build/experiments/bounded-scalars-report
python3 -B scripts/proofs/verify-proof-profile.py --operation PrivateClaim.claim \
  --report-dir "$private" --check-record
python3 -B scripts/proofs/verify-proof-profile.py --operation BoundedScalars.apply \
  --report-dir "$bounded" --require-gate source-functional --require-gate source-privacy
python3 -B tests/check-retained-proof-profiles.py --private "$private" --bounded "$bounded"
```

Choose one mode. `--check-record` accepts a matching record with disclosed
gaps. Repeat `--require-gate` to require specific checks. `--require-all`
requires every listed gate and currently fails for both operations. Exit 1
lists unmet requirements and repairs. Exit 2 signals invalid input or drift.
The JSON output names the proof declarations and propositions. Offline review
does not run Lean, rebuild artifacts, inspect a live ledger or approve release.

### Check both Foundation operations together

Using the same directories, run the local policy check from the repository root.

```sh
python3 -B scripts/proofs/review-foundation-records.py --policy source-v1 \
  --record "PrivateClaim.claim=$private" --record "BoundedScalars.apply=$bounded"
```

`source-v1` requires the exact operation set, registered functional and privacy
declarations, policy identities, target, and checked source and artifact gates.
Privacy covers the successful source executions specified in each report.
Missing, repeated, extra or crossed records fail. Output follows the pinned
Foundation order regardless of argument order.

Use `--policy strict-v1` to require all operation gates and discharge of every
open Foundation requirement. Both operations currently fail. The
`foundation/` entries identify broader obligations, including elaboration and
independent review. Some overlap with individual gates. Each diagnostic names
the affected operation and required evidence. A retained record alone cannot
discharge an open Foundation requirement. Both policies exclude constructors,
generic operations, generated operations and aliases.

## Eligibility registry in a two-contract build

Run the [author exercise](proof-registration.md#author-exercise-with-the-eligibility-registry)
to check the functional and privacy roles against the real source.
To inspect the model digest or render the selected operation's report,
run one of these commands.

```sh
bash scripts/proofs/replay-eligibility-workbench.sh --model-digest
bash scripts/proofs/replay-eligibility-workbench.sh --profile "$MODEL_SHA256"
bash scripts/proofs/replay-eligibility-workbench.sh --markdown "$MODEL_SHA256"
```

The first command prints a candidate digest. For a trusted review, supply
a digest from an independently approved model export. Recomputing a digest
and passing the value straight back checks consistency only. The two report
commands export both roles from fresh source modules, replay the exports,
check the selected registration and compare both contracts’ emitted plans
and circuits with the [escrow receipt](eligibility-escrow-funded-receipt.json).
The `funded-receipt-reference` gate pins the complete saved receipt by SHA-256.
The report lists the historical compiler revision, height and statement sizes.
Related evidence includes the two recorded statement digests and the fresh
vault artifact digests. A new receipt requires review and a new pin.
This offline comparison neither replays the proofs nor checks finality.
Each command removes the temporary exports and artifacts on exit. Redirect
stdout to retain the JSON or Markdown.

The 16 December local replay used model SHA-256
`36890c6d154dfaee3a5afdc4543b802b6c1bed8a003a201a9572c4b2e7509a3b`.
The report covers `EligibilityRegistry.authorize` only. The
`registry-preservation` check compiles the [operation proof](../../proofs/EligibilityRegistryOperation.lean)
and compares both fresh files with the selected lowering and independent
decoders. This local check is separate from the two exported source roles.
Independent model and policy review, equivalence with Rust execution,
host behavior, deployment identity and whole-compiler preservation are open.
The source privacy result
excludes failures. The vault artifact match gives no source proof for `EscrowVault.release`.
The [joined authorization and payout proof](eligibility-escrow.md#joined-authorization-and-payout)
runs separately in the composition replay.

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

## Verified BoundedScalars snapshot

A fresh full report ran with the code from
`ada1574c0290916e5e5cb44ab7b5217c0956c802`. The shared profile contains four
roles. Each role has the exact axiom closure `[propext, Classical.choice,
Quot.sound]`.

| Role | Proof declaration | Proposition SHA-256 | Model SHA-256 | Proof-export SHA-256 |
| --- | --- | --- | --- | --- |
| `functional` | `Noctium.BoundedScalarsVerification.functional` | `686224e5e672bdeca2008ea8f9a4cb77889362d2419d41e76ed8a4766ab6ec5f` | `f9e8b76020fdb5314150f593bd8cbf155d7d1cb830b740c599696c03c4dd688f` | `236ea43d5e2f245f9a2d7ef2327b06866abf30111cfd7f5daf76be247ff2c4f4` |
| `privacy` | `Noctium.BoundedScalarsVerification.privacy` | `eae82866076eb4e52f13c35e1fdb2a5fa46ba5f93a3b557a353eab34b00a3577` | `f9e8b76020fdb5314150f593bd8cbf155d7d1cb830b740c599696c03c4dd688f` | `236ea43d5e2f245f9a2d7ef2327b06866abf30111cfd7f5daf76be247ff2c4f4` |
| `operation-soundness` | `BoundedScalarsAuditFixtures.soundness` | `67bbe7bf82db68f8de397a53973da534ac9a432dbb2f73c6ec83c7e296810d9f` | `a195193fe28c5ad05dd77d660589858ea18e8900b36af7f601dee4ee3ffe95c5` | `5d7458afada0e8006fa54f4922ccd3ca7cea02b8080e90fd173a9df5d8ed3ba6` |
| `operation-completeness` | `BoundedScalarsAuditFixtures.completeness` | `db19ca98f354ebea7f3c3079a2bb78a3260ce9366bf12e044b9c84f62e6819f3` | `a195193fe28c5ad05dd77d660589858ea18e8900b36af7f601dee4ee3ffe95c5` | `5d7458afada0e8006fa54f4922ccd3ca7cea02b8080e90fd173a9df5d8ed3ba6` |

The operation rows name the audited wrapper declarations. Each wrapper has the
original theorem's type and a proof term referring to that theorem. The
proposition hashes come from fresh inspection of the original soundness and
completeness declarations.

The run checked source-functional, source-privacy, the named operation roles,
and artifact identity. The `funded-receipt-reference` check compares the
fresh manifest, Impact plan and ZKIR with the [pinned receipt](bounded-scalars-funded-receipt.json).
Only the two operation roles include the receipt, bundle, K7 parameter and
verifier-key digests as related evidence. The source roles carry no receipt
dependency.

The [development chain run](bounded-scalars-finality.md) rejected 509 before
submission and finalized 510 at block 8. The report does not repeat the
network audit. Native semantic preservation, host ABI, finalized ledger
identity and whole-compiler preservation remain open in this profile.

The four output files have the following SHA-256 digests.

| Output | SHA-256 |
| --- | --- |
| `report.json` | `ee3529e15aa9b0f30f321bd2b6b64ece43486c914208ffc3bb599d4d99ed9328` |
| `report.md` | `6bba1fde84b4083144811263bbda346a74afdac5efca312207fae0ec25fce076` |
| `proof-profile.json` | `0a691d42c6f2224253fed4577cc9ed0c437366c4e13380e34208035066dc0107` |
| `proof-profile.md` | `d8aa65332d2c446eb4dd02801dae154cd7142448e91d14b7d936265e1760a841` |

On 16 December 2026 the sequential replay took about 448 seconds. The
parallel replay took 210 seconds on the same 48 GiB Mac. All four files
matched byte for byte. The second run also benefited from a warm build
cache, so the difference includes both effects.

The report driver builds shared Lean dependencies first. It runs the source
and operation checkers in separate workspaces and checks two rejection
cases at a time. Both readers finish before the next pair reuses the
scratch export. Add `--serial` to the report command to run one checker at
a time on a machine with less memory.
