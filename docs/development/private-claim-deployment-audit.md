# Noctium PrivateClaim deployment audit

> Some results on this page are not confirmed for the current target, Ledger 10.1.0.0-rc.2 with ZKIR 4.0.0-rc.2. They were recorded with an earlier compiler build or an earlier Midnight version, or still need a review. The version of a result is known only where the page names it. The [open list](../compatibility/pending-evidence.json) names each one.

This audit joins the selected PrivateClaim source certificate to native key generation and a particular finalized deployment. Its guarantee is `PrivateClaimDeploymentIdentity/v1`, for the ZKIR 4.0.0-rc.2 profile and the existing `successfulClaimPublicTranscriptV1` observer. The node applies ledger 10.1.0.0-rc.0; our runtime uses 10.1.0.0-rc.2. The result is a qualified identity statement under the recorded native, toolchain, SRS and trusted-node assumptions.

The controller starts by running the closed [exact-byte artifact audit](private-claim-artifact-certificates.md), using an independently supplied authority digest. It then generates and checks native keys, constructs an authenticated public bundle and checks the actual deployed operation and initialized state. A public auditor needs public artifacts and a trusted node endpoint. Witnesses, wallet seeds and private journals are excluded from the public verification interface.

## Ledger 10 development replay, 26 December 2026

The [public record](../../tests/private-claim-current.json) links the
[ledger-only certificate](private-claim-ledger-review.md) to the deployment.
The CLI and Rust produced identical prover and verifier keys for the
55-instruction call. The standalone relation supplied no deployment key.

The local chain finalized deployment at block 25 and the claim at block 28,
both at extrinsic index 4. The [state check](../../tests/private-claim-current-state.mjs)
decoded both transactions and replayed the 21-operation transcript. The call
inserted one true entry into the empty spent map and preserved the campaign
ID and accepted root. All 1,878 bytes of the reconstructed state matched
the receipt.

The first audit checked the public record at height 38. After a clean
shutdown, a second node restored the block and ledger databases.
The [restored audits](../../tests/private-claim-restored.json) at heights
60 and 77 reproduced both observations. Only the finalized head hash and
height changed.

Run the first two checks from a clean checkout. They check the recorded
claims and reject substitutions. They perform no consensus or proof replay.

```sh
python3 -B tests/check-private-claim-current.py
python3 -B tests/check-private-claim-restored.py
```

With the retained run directory, append `--raw "$RUN"` to each command
to compare public files, regenerated keys and observations. With the locked
Ledger 10 package installed under scripts/zkir, also run
`node tests/private-claim-current-state.mjs --raw "$RUN"`.
A fresh proof and finality audit requires the exact source authority,
public candidate, native tools, material, deployment record and a trusted
node retaining this history. An empty chain with the same genesis lacks
these receipts. The database archive, private journal and invocation
configuration stay local.

The SDK receipt workflow creates a fresh deployment per host from the
reviewed K9 bundle. Offline preflight checks fixture pins and exercises the
receipt parsers with retained public data. Offline report review checks the
retained receipts against independently reviewed digests. With `--execute`,
the local auditor checks fresh inclusion and verifies the submitted proof
against the deployed key before teardown. See the
[Swift and Android K9 receipt replay](private-claim-receipt-replay.md).

This result depends on the native implementations, SRS provenance,
qualified host and trusted node. Business specification approval,
universal compiler correctness, consensus verification and proof-byte
zero knowledge remain open.

The [specification](../../tests/deployment57-public/specification.json)
names the source commit, source tree and authority digest. The public record
also identifies the runtime source and the helper used for this run.

## The checked join

The externally pinned source audit retains the source commit/tree and closure, compiler product, imported products, trusted model, theorem closure, selected profile and exact artifact bytes. It replays the selected source and native proof obligations through the kernel. The deployment controller retains the trusted authority's source, compiler and imported products, model, certificate and artifacts under their independently pinned hashes. It executes the unchanged checker from that private snapshot. Candidate code and initializers are never executed by the source checker.

Key generation consumes exactly `PrivateClaim.claim.zkir`, the audited 55-instruction CALL relation. The 27-instruction `claimRelation.zkir` is the standalone relation and is excluded as the deployed key-generation input. The selected native CLI runs `zkir compile` against a retained copy of those CALL bytes and the exact pinned SRS. The invocation record binds the input, SRS, native source revision, executable, Cargo lockfile, Rust version, command and output keys.

The selected Rust implementation independently calls `IrSource::keygen` with the same retained CALL bytes and checked SRS. Both serialized outputs must equal the CLI-produced proving and verifier keys. A manifest listing independent circuit and key hashes does not satisfy this step. Public verification re-executes CLI key generation and Rust regeneration, compares the actual key bytes and then verifies the observed call proof against the regenerated expected verifier key.

The native tool pin is `midnight-zkir` source revision `57039d9cb4648424f563197b07be89dd198df704`, Rust 1.100.0, as `midnight-releases.json` names it for release 4.0.0-rc.2. The requested release, source revision, executable and lockfile identify the selected build. The native ledger dependency keeps its existing exact git pin. The native CLI provenance describes the actual CLI invocation. Rust helper execution has a separate externally supplied executable digest.

`artifacts::assemble` and `verify` retain the selected public payload bytes. The join requires the bundle's compiler digest to equal `compilerDigest` in the pinned specification, and compares its source, plan, CALL, profile and metadata with the audited identities. `PreparedProof` freezes the call, checks the real local proof with the retained verifier key and attaches the native ledger proof. SDK 60 funds, approves, seals, submits, observes finality and reconciles its private journal through the existing host interfaces.

The manifest fixes the content of the compiler and names no commit. The controller compares `sourceCommit` in the specification with the audited authority. To tie the bundle to that commit, recompute the digest there and compare it with `compilerDigest`:

```sh
python3 scripts/compiler_identity.py at SOURCE_COMMIT
```

## Initialization and revision

The public specification independently selects `acceptedRoot`, `campaignId` and an explicitly empty `spent` map. Private invocation configuration does not define the expected deployment. Before execution, the helper compares its constructed state with the complete expected native `ContractState`:

- The expected public root and campaign, with the native charged-state encoding and an empty map.
- Exactly one `claim` operation with the regenerated key in `ContractOperation.v4`, no key of an earlier version and no stored IR.
- Empty balances and maintenance authority with an empty committee, threshold 1 and counter 0.

The native constructor derives the address from the full deployment state and nonce. Public verification requires the independently supplied expected address and deployment-record digest, derives native transaction and intent hashes from the sealed public bytes and checks the exact action, address and entrypoint.

At the finalized deployment block, the complete observed initial state must match. The later valid claim must be accepted with the exact expected native state and a proof which verifies under the regenerated key. Receipt checking links numbered parent hashes through the captured finalized head and checks the exact extrinsic, event phase/index, native transaction ID, contract event, address and full state.

A final read checks the current operation map and maintenance authority against the original revision. A different key, entrypoint, stored IR or maintenance revision invalidates the old qualification. Restoring an earlier key after a maintenance counter change also invalidates it. Mutable claim data such as the spent map is observed at the recorded call block and is excluded from the current code-revision comparison.

The retained negative tests use real public native keys and states. They exercise changed-key and maintenance-counter snapshots. The fixture starts with no maintenance committee, so this qualification does not authorize or perform a live upgrade.

## Parameter snapshots and live quotes

Cryptographic key generation uses the SRS, separately from native `LedgerParameters`. The specification pins the complete canonical parameter bytes and a finalized block hash/height. The verifier reads those exact bytes at that historical reference and links that block to the captured finalized head.

Native `apply_post_block_update` changes `LedgerParameters.fee_prices` as block fullness changes. The guarantee explicitly selects `adaptive-fee-prices-v1`. Later execution and auditing permit only this native typed field to vary. Every other parameter must match through canonical serialization of the native structure. The implementation replaces the expected structure's `fee_prices` with the actual typed field and compares the complete encoded structures. It does not mask byte offsets or relabel a normalized hash as a full parameter hash.

Each SDK funding step records the full actual parameter bytes, SHA-256 and finalized reference from the precise snapshot supplied to funding and sealing. Public auditing authenticates every recorded quote against its historical block. Mutating prices in the originally pinned snapshot still rejects. Genuine later protocol price updates pass with their own full quote hashes. Changes to cost models, limits, DUST parameters, TTLs, adjustment policy or any other field reject this revision.

The read-only native runtime API is `MidnightRuntimeApi_get_ledger_parameters`, decoded as the checked Result/Vec envelope followed by the complete native tagged parameters. The adapter validates the pinned runtime and metadata and the reference's finalized ancestry before accepting the bytes. Runtime upgrades fail closed.

## Reproduction interfaces

Build the Rust helper from the intended reviewed SDK source:

```sh
cargo +1.100.0 build --manifest-path runtime/Cargo.toml --locked \
  --no-default-features --features localnet \
  --example audit_claim_deployment
```

Measure and independently pin its executable SHA-256. The Python controller requires `--rust-helper` and `--rust-helper-sha256` on every command. It reads each bounded regular input once, hashes and parses the same retained JSON bytes, and executes only retained CLI/helper bytes checked against the original independent pins. Executable and invocation snapshots are temporary and private. Run Python without optimization, since optimized execution is rejected.

The public input set consists of the independently pinned issue 56 authority and audited candidate, the public deployment specification and digest, the qualified native CLI build manifest/executable, and exact native SRS bytes. The specification records:

```text
schemaVersion: 1
guaranteeVersion: PrivateClaimDeploymentIdentity/v1
authoritySha256, sourceCommit, sourceTree
compilerDigest
entrypoint: claim
initialization: acceptedRoot, campaignId, spent: []
policy: ledger network ID, genesis, runtime spec/transaction versions,
        selected contract profile and DUST budget
ledgerParametersSha256, ledgerParametersBlockHash, ledgerParametersHeight
ledgerPricePolicy: adaptive-fee-prices-v1
srsSha256, nativeToolchainSha256
runtimeCodeHash, metadataSha256
```

The helper's `measure-parameters` request performs a public native snapshot read and writes canonical parameter bytes plus their finalized reference. Its result is explicitly a measurement. The operator supplies the independent specification pin; a candidate's own digest is insufficient authority.

The controller is `scripts/proofs/check-private-claim-deployment.py`. Every command requires these public arguments:

```text
--authority AUTHORITY.json --authority-sha256 TRUSTED_AUTHORITY_SHA
--audit-bundle AUDITED_56_DIRECTORY
--specification SPECIFICATION.json --specification-sha256 TRUSTED_SPEC_SHA
--native-toolchain BUILD_MANIFEST.json --native-cli NATIVE_ZKIR
--srs PINNED_SRS --rust-helper RUST_HELPER
--rust-helper-sha256 TRUSTED_HELPER_SHA --output NEW_DIRECTORY
```

`build` additionally takes `--ledger-parameters PINNED_NATIVE_PARAMETERS`. It consumes no private invocation configuration. Its output contains the native public bundle, exact source-audit result, CLI invocation record, independent Rust comparison and a completion manifest.

For the current controller, independently review and retain the SHA-256 of the outer public build manifest before execution. Supply the same digest for verification. The controller rejects changed material before rebuilding keys. Both execution and verification reconstruct the native manifest and material identity from audited inputs. Raw execution diagnostics stay in temporary private storage. Only a checked public result is retained. The historical checkout below predates this argument.

`execute` additionally takes `--deployment-bundle PUBLIC_BUILD`, `--material-sha256 REVIEWED_MANIFEST_SHA`, `--endpoint LOOPBACK_RPC`, `--private-config PRIVATE_INVOCATION`, `--private-journal PRIVATE_DIRECTORY` and `--parameter-cache EXPLICIT_CACHE`. The retained development execution requires both `--approve` and `--public-development-genesis`. That fixture is restricted to the qualified isolated development genesis. The Rust application performs proof, funding, sealing, submission and journal reconciliation in-process. Preparatory source auditing and key-generation tools run outside that application path. See [native-client.md](native-client.md) for SDK 60's host and cancellation contract.

Private invocation request files are temporary and private. Public outputs contain no witness, seed or private journal. Keep the host journal outside the public output directory. The example's Boolean host write is an SDK integration fixture, separate from source-program private-effect assurance.

`verify` additionally takes `--deployment-bundle PUBLIC_BUILD`, `--material-sha256 REVIEWED_MANIFEST_SHA`, `--endpoint TRUSTED_LOOPBACK_RPC`, `--record PUBLIC_DEPLOYMENT.json`, `--record-sha256 TRUSTED_RECORD_SHA` and `--expected-address EXPECTED_ADDRESS`. It accepts no private configuration, seed or journal argument. The record pin and address must come from the intended deployment reference, independently of candidate claims. A public audit replays the source audit, both key-generation paths, historical/full-state checks, actual call-proof verification, a replay of the proved transcript that must give the whole recorded state after the call, and the current operation-revision check.

The selected adapter deliberately targets an explicit loopback development node. A production host requires its own qualified endpoint/finality policy and wallet adapter. The controller does not deploy to production.

## Published public fixture

The [public fixture](../../tests/deployment57-public/) contains the
specification, deployment record, audit, native toolchain description
and ledger parameters. The [current record](../../tests/private-claim-current.json)
pins the deployment and audit. The audit also pins the deployment.

Run from the repository root. Set `PUBLIC` to `tests/deployment57-public`
and `WORK` to a new directory under `build/experiments`. Review the
source commit in the specification and the measurement digest independently
before using the trust input. The following commands rebuild the authority
and candidate from the named source.

```sh
set -euo pipefail
check_artifacts() {
  python3 -B scripts/proofs/check-private-claim-artifacts.py "$@"
}
SOURCE_COMMIT=$(python3 -c 'import json, sys; print(json.load(open(sys.argv[1]))["sourceCommit"])' "$PUBLIC/specification.json")
check_artifacts measure --trusted-source-commit "$SOURCE_COMMIT" --output-dir "$WORK/measure"
check_artifacts prepare-authority --trust-input "$WORK/measure/measurements.json" \
  --trust-input-sha256 d44b8ac9860459bdf8eff2af4bee418d63f55a6b9f7282fe0e61badf4911ec72 \
  --output-dir "$WORK/authority"
check_artifacts build-candidate --authority "$WORK/authority/authority.json" \
  --authority-sha256 279c487047757946aaa88d1e136650f04e05f7286da8f51c91cd960ea3162006 \
  --bundle "$WORK/candidate"
```

Use the pinned ZKIR program as `NATIVE_CLI`, the K9 parameters as `SRS`
and the reviewed executable as `HELPER`. Set `APPROVED_HELPER_SHA` to its
independently approved SHA-256. The material digest below binds the
producer executable as well as the regenerated keys. A different helper
requires a separate review of the resulting material.

Set `RPC_ENDPOINT` to a trusted loopback node retaining the original
history. An empty chain with the same genesis lacks the required blocks.
The build uses public inputs. Verification reads the recorded transactions,
receipts and states from the node.

```sh
set -euo pipefail
controller() {
  audit_mode="$1"
  shift
  python3 -B scripts/proofs/check-private-claim-deployment.py "$audit_mode" \
    --authority "$WORK/authority/authority.json" \
    --authority-sha256 279c487047757946aaa88d1e136650f04e05f7286da8f51c91cd960ea3162006 \
    --audit-bundle "$WORK/candidate" \
    --specification "$PUBLIC/specification.json" \
    --specification-sha256 309bd711037b5c801cf9bf9de4d188df7dea23416bb1d147619119e02b8fbba6 \
    --native-toolchain "$PUBLIC/native-toolchain.json" --native-cli "$NATIVE_CLI" \
    --srs "$SRS" --rust-helper "$HELPER" --rust-helper-sha256 "$APPROVED_HELPER_SHA" \
    "$@"
}
controller build --output "$WORK/public-material" --ledger-parameters "$PUBLIC/ledger.params"
controller verify --output "$WORK/public-audit" \
  --deployment-bundle "$WORK/public-material" --endpoint "$RPC_ENDPOINT" \
  --material-sha256 827fc0b7a89a11c0c6a579ce57e26a66430891d6a2a6908595d9bb759a21d9e1 \
  --record "$PUBLIC/deployment.json" \
  --record-sha256 5dfc48dfd406851f0992239ef18eb08c77e2ac791e070c9a552ebaaf00826400 \
  --expected-address 93b15b1fbf6c7ea918ea57d72d27b15cabde26e4bdd855ed01450d6d72e06bc9
```

## Evidence and assumptions

The [trusted-node run](private-claim-deployment-audit-receipt.json) finalized deployment at height 490 and the selected claim at 493. The public audit checked 15 refusals. This run did not independently replay the source certificate.

The guarantee assumes qualified native key generation, the selected parser/VM/prover/verifier implementations and their cryptographic assumptions. SRS ceremony provenance and pairing relations remain externally trusted. The host supplies trusted toolchain and durable-store capabilities. Finality, canonical history, parameter/state reads and runtime-code identity rely on the selected trusted node; this adapter supplies no consensus light-client proof.

The source certificate preserves its reviewed model/policy and axiom closure. The operator's root/campaign selection does not acquire unconditional business-specification review. Proof-byte zero knowledge, bootstrap verification and universal compiler preservation remain separate claims. Original source-audit and assembler status fields retain their original layer scopes; the joined result reports the selected deployment identity qualification.
