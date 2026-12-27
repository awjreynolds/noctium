# BoundedScalars completeness evidence

Foundation strict review keeps the `native-completeness` role open for
`BoundedScalars.apply`. The criterion calls for a supported native execution
for every admitted source success. The Lean proof establishes existence in
the decoded ZKIR and Impact models. Covering the production execution
requires evidence of agreement between those models and the Rust processor.

## What the replay checks

The [completeness theorem](../../proofs/BoundedScalarsPolicyBridge.lean)
starts with an admitted invocation whose registered source execution
succeeds. For the certified plan and circuit, the theorem constructs a
satisfying ZKIR assignment with the invocation's ordered public and private
streams. The modeled Impact execution preserves the source result,
postcondition and invariant. The exact successor and ordered Impact groups
belong to the same invocation. The operation declares an empty committed
return.

The supplementary replay uses the [independent bridge statements](../../scripts/proofs/BoundedScalarsPolicyModel.lean)
and the existing [byte certificate check](../../tests/scalars/BoundedScalarsIdentity.lean).
The bridge checker verifies the exact proposition against the reviewed model
in a fresh kernel. The certificate checks a private copy of the pinned plan
and circuit, including the production emission, target profile and 35 decoded
instructions. The test calls `reject` for twelve artifact changes. The proof models
receive the actual prior cell as an input. Rust host ABI, processor agreement,
proving, verification, deployment and finality still need separate evidence.

## Generate and review the record

Run the optional evidence check from the repository root with a new output
path.

```sh
bash scripts/proofs/replay-foundation-source-profile.sh strict-v1 \
  --bounded-completeness-output build/experiments/bounded-scalars-completeness.json
```

The replay compares fresh and retained results and writes the record. Strict
review exits with status 1 and emits the same 18 diagnostics as the default
review. The optional record appears as `supplementaryEvidence` on the open
`BoundedScalars.apply` completeness role. Source review still exits with
status 0 when the source checks pass.

For offline review, use both [retained operation reports](proof-profiles.md#check-both-foundation-operations-together)
and a digest from your separate review of the supplementary record. The
record binds the exact proposition and axiom closure to the reviewed model,
proof export, registered source policy, target, manifest, plan and circuit.

```sh
python3 -B scripts/proofs/review-foundation-records.py --policy strict-v1 \
  --record "PrivateClaim.claim=$private" --record "BoundedScalars.apply=$bounded" \
  --bounded-completeness-record "$record" --bounded-completeness-sha256 "$reviewed_digest"
```

Use `--format markdown` to read the proposition and scope alongside the
remaining requirements. The optional evidence leaves every strict repair
and release gate in place.
