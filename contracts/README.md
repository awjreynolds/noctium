# Shared contracts

Proofs and tests import the same contract declarations here. Keep assertions and test commands in the importing files.

| Subject | Files |
| --- | --- |
| Construction and state | `ConstructorPreflight.lean`, `MapCounter.lean`, `NestedMapSize.lean`, `Issue43*.lean` |
| Effects | `EffectCall*.lean`, `EventAssertionRollback.lean` |
| Helpers and witnesses | `GuardedWitness.lean`, `HelperLowering*.lean`, `OpaqueByteWitnessCell.lean`, `WitnessSource.lean` |
| Scalars and native operations | `GuardedScalar*.lean`, `Native*.lean` |
| Composition and verification | `IndependentComposition.lean`, `Verification.lean` |
