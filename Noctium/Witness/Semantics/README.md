# Parts of the witness semantics

The model of what a host does with private values. Import a part only from here, from its front or from `RecordReplay`: shared helpers lie in `Noctium.Witness.Semantics.Internal`, and [a rule](../../../docs/development/code-rules.md#internal-names-of-a-divided-module) refuses any other use.

| File | Subject |
| --- | --- |
| `Machine.lean` | Requests, grants, the machine state and its monad |
| `RuntimeValues.lean` | Types, casts, equality, coercion and aggregates of runtime values |
| `HostBoundary.lean` | Grants, typed replies, recorded and replayed witness calls, staged writes |
| `NativeAdmission.lean` | Which programs the model accepts |
| `ReplayInputs.lean` | From a tape to the complete native inputs |
| `Evaluator.lean` | Evaluates terms and bodies |
| `RecordingRules.lean` | A recording step keeps the earlier tape and only appends to it. It may change the staged state and the journal: a granted stage does, without touching the tape. Pure steps change no state |
| `RecordingSafety.lean` | The evaluator keeps the earlier tape in the same sense |
| `OperationResults.lean` | What an operator does with its operands changes no state and gives a stable result |
| `ErasedProgram.lean` | Lookups and checks give the same for the erased program |
| `SuccessfulReplay/Relation.lean`, `SuccessfulReplay/WitnessCall.lean`, `SuccessfulReplay/HelperCall.lean`, `SuccessfulReplay/Term.lean`, `SuccessfulReplay/Body.lean`, `SuccessfulReplay/Evaluator.lean` | A source run that succeeds is replayed with the same value |
| `FailedReplay/Relation.lean`, `FailedReplay/WitnessCall.lean`, `FailedReplay/HelperCall.lean`, `FailedReplay/Term.lean`, `FailedReplay/Body.lean`, `FailedReplay/Evaluator.lean` | A source run that fails is replayed with the same error, if the host refused nothing at its boundary |
| `BoundaryExamples.lean` | Runs with grants, refusals and failures. Nothing imports it |
| `../Semantics.lean` | Records a run and replays it |

Both replay folders have the same files: `Relation` defines the simulation and its rules. `WitnessCall`, `HelperCall`, `Term` and `Body` treat one construct each. `Evaluator` joins them by induction.

