# Check the proofs

Run these commands from the repository root with the pinned Lean toolchain.

```sh
lake build Proofs
```

Lake checks 440 proof modules and their imports. [The registration tests](../tests/Verification.lean#L75) deliberately supply two unfinished proofs to check rejection. Lean reports two warnings for those tests.

To check [entry_disclosure_valid](PrivateClaim.lean), which checks the disclosure policy for the claim entrypoint, build its module.

```sh
lake build proofs.PrivateClaim
```

Lean checks declarations in module order. Lake reuses unchanged modules. To see a theorem's assumptions, run `printf 'import proofs.PrivateClaim\n#print axioms Noctium.PrivateClaimProofs.entry_disclosure_valid\n' | lake env lean --stdin` after the build.

## Proofs with generated inputs

41 burn and burnFrom modules read fresh token files from `NOCTIUM_TOTAL_SUPPLY_FIXTURE_DIR` during elaboration. Another 146 modules import them. The target omits both groups. Run `python3 scripts/proofs/check-lake-target.py` to list each name and check the target's roots.

For the [whole-call theorem](EffectCallExact.lean), run `bash scripts/proofs/replay-effect-calls.sh`. The script emits the token files before checking the imports of `Noctium.EffectCall.iff_source`. It also checks emitted calls against the model. The [token replay](../scripts/proofs/replay-confidential-token-transfer.sh) prepares the burn fixtures.

Lake checks Lean code. The replay scripts also check generated files and the project's axiom policy. Keep running those scripts.
