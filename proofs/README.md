# Check the proofs

Run this command from the repository root with Python 3, Git and the pinned Lean toolchain.

```sh
lake build Proofs
```

The target checks every Lean file under this directory and its local imports. The [runner](../scripts/check-unrun-lean.py) passes repository-relative paths to Lean. Several proofs compare source positions, including the file name. Each run writes fresh proof modules to a temporary directory.

To check [entry_disclosure_valid](PrivateClaim.lean), which checks the disclosure policy for the claim entrypoint, select its module.

```sh
lake -Kproof=proofs.PrivateClaim build Proofs
```

Lean checks the module and its imports. Select [proofs.EffectCallExact](EffectCallExact.lean) to check the whole-call theorem.

## Proofs with generated inputs

The burn and burnFrom proofs read token files from `NOCTIUM_TOTAL_SUPPLY_FIXTURE_DIR`. When a selected module or an import needs these files, the target builds the compiler and emits ledger and witness files for [ConfidentialToken](../examples/openzeppelin/ConfidentialToken.lean). The target includes these proofs. Run `git grep -l NOCTIUM_TOTAL_SUPPLY_FIXTURE_DIR -- 'proofs/*.lean'` to list the readers.

The [registration tests](../tests/Verification.lean#L75) deliberately supply two unfinished proofs to check rejection. The runner checks the expected warnings.

The [whole-call replay](../scripts/proofs/replay-effect-calls.sh) also compares emitted calls with the model. The [token replay](../scripts/proofs/replay-confidential-token-transfer.sh) checks the token artifacts. Keep running the replay scripts for their artifact and axiom checks.
