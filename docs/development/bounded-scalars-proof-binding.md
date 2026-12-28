# Offline native proof for BoundedScalars.apply

> Some results on this page are not confirmed for the current target, Ledger 10.1.0.0-rc.2 with ZKIR 4.0.0-rc.2. They were recorded with an earlier compiler build or an earlier Midnight version, or still need a review. The version of a result is known only where the page names it. The [open list](../compatibility/pending-evidence.json) names each one.

This check generates fresh keys and an offline proof for the
`BoundedScalars.apply` relation on Ledger 10 and ZKIR 4.0.0-rc.2. It starts with
the public fixture `total = 0`, `expected = 510` and two synthetic private
operands of 255. The native checker accepts the prepared operation, whose
local state transition writes 510 and has no committed returns.

The test assembles the public statement from the prepared call's binding
field, communication commitment and ordered Impact input fields. The pinned
operation runs every Impact group. The official verifier accepts the proof
against these fields. The same verifier rejects the same proof against the
public statement prepared from the same initial state and operands with
`expected = 509`. The binding and communication commitment stay fixed.
The expected value appears in the Impact fields, including the first push.
Changing only that push field also invalidates the proof. The test changes
the ZKIR or target profile bytes and checks rejection before key generation.

## Reproduce

Run from the repository root with Lean 4.35.0, Rust 1.100.0 and the locked
runtime dependencies. The input digests match the
[reviewed operation report](bounded-scalars-policy.md#operation-report) and
the [retained artifact record](../../tests/bounded-scalars-audit-evidence.json).
The [Midnight SRS catalog](https://github.com/midnightntwrk/midnight-trusted-setup/blob/main/MIDNIGHT_SRS_CATALOG.md)
lists the official parameters for the measured circuit size.

```sh
(
  set -eu
  mkdir -p build/experiments
  scratch=$(mktemp -d "$PWD/build/experiments/bounded-scalars-proof.XXXXXX")
  trap 'rm -rf "$scratch"' EXIT
  profile=profiles/midnight-ledger-10-zkir-4.0.0-rc.2-target.json
  profile_sha=3fbf0838a7af4a60eed2ec47f8148c789ab5d3ab76f281a688ac38abe54be871

  lake build Noctium.Cli Noctium.Compiler Noctium.Frontend
  lake env lean --run NoctiumMain.lean compile examples/BoundedScalars.lean \
    --target "$profile" --emit ledger --output "$scratch/artifacts"
  python3 scripts/proofs/check-source-operation-artifacts.py \
    --artifacts "$scratch/artifacts" --profile "$profile" --profile-sha256 "$profile_sha" \
    --contract BoundedScalars --entrypoint apply

  curl --fail --location --silent --show-error \
    https://srs.midnight.network/midnight-srs-2p9 --output "$scratch/srs"
  printf '%s  %s\n' b9009f1098bcefffec3c461ab3a5e3a17f7e5599f0f08c70fcdc55a89227bcbd "$scratch/srs" | shasum -a 256 --check

  NOCTIUM_BOUNDED_SCALARS_PROOF_DIR="$scratch/artifacts" \
  NOCTIUM_BOUNDED_SCALARS_PROOF_SRS="$scratch/srs" \
    cargo +1.100.0 test --locked --manifest-path runtime/Cargo.toml \
      --test bounded_scalars_proof_binding \
      -- --ignored --nocapture --exact bounded_scalars_apply_generates_and_binds_a_native_proof
)
```

The test independently pins the bytes of the source, profile, schema-4
manifest, ZKIR and Impact plan before loading the circuit. The binder checks
the manifest's operation selection and file roles. The Rust test checks the
measured row power and the official SRS digest and encoding. The test prints
one JSON record with the source and artifact digests, locked Ledger and ZKIR
revisions, SRS digest, verifier-key digest and public-statement digest.
The statement digest hashes the ordered concatenation of the native tagged
field encodings. The key digest hashes its native tagged encoding. The proof,
key material and prepared private inputs stay in memory.

This evidence relies on the pinned source build and file inputs, the official
SRS, the runtime's Impact preparation and the native prover and verifier.
Proof generation uses OS randomness. The diagnostic call uses the runtime's
offline binding context. Host verification, key installation, deployment and
ledger finality remain qualification work under
[#101](https://github.com/awjreynolds/noctium/issues/101).
