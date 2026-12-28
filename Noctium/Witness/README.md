# Private values for the host

`../Witness.lean` builds the host plan. The files here describe what the host does with it.

| File | Subject |
| --- | --- |
| `Ledger.lean` | Ledger reads that the host answers |
| `HostCasCorrelation.lean` | Which reply of a compare-and-swap belongs to the pending request |
| `StageErasure.lean` | Dropping private stages keeps every term, witness call and result in order |
| `Semantics.lean` | Records a run and replays it: `recordInvocation`, `replayInvocation`. No replay proof |
| `RecordReplay.lean` | A recording and its replay agree, under [the premises below](#what-the-replay-theorem-needs) |

## Parts of `Semantics/`

Start with `Semantics.lean` for the model, with `RecordReplay.lean` for the theorem. Import a part only from here: shared helpers lie in `Noctium.Witness.Semantics.Internal`, and [a rule](../../docs/development/code-rules.md#internal-names-of-a-divided-module) refuses an outside import of a part and an outside use of the qualified name. It does not see a bare `Internal.name` inside the folder of another divided module.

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
| `SuccessfulReplay/` | A source run that succeeds is replayed with the same value |
| `FailedReplay/` | A source run that fails is replayed with the same error, if the host refused nothing at its boundary |
| `BoundaryExamples.lean` | Runs with grants, refusals and failures. Nothing imports it |

Both replay folders have the same files: `Relation` defines the simulation and its rules. `WitnessCall`, `HelperCall`, `Term` and `Body` treat one construct each. `Evaluator` joins them by induction.

## What the replay theorem needs

A replay that differs from its recording in result, cursor or tape is refused with `differingReplay`. A `ReplayReport` holds the recorded observation and the proof that these three are equal, so it cannot exist without the comparison. [`replayInvocation_ok`](RecordReplay.lean) states when one is returned. The result before the comparison has another type, `Internal.RawReplay`.

[`recordInvocation_replayInvocation_matches`](RecordReplay.lean) says that this comparison never refuses an admitted recording, and that a returned report has the recorded result, cursor and tape, the initial staged state and an empty journal. It assumes:

- The program and its erased form pass `syntacticPreflight`.
- `InvocationBoundaryAdmission`: the source run has an empty list of boundary rejections. A denied stage write, a failed stage cast and a refused provider callback are such rejections, so the theorem says nothing about those runs.

Other checks can still refuse, for example when the inputs are not those of the recording.

For the evaluator alone, `FailureSim` in `FailedReplay/Relation.lean` needs the empty list before and after the run.

## To change

- An operator: its case in `Evaluator.lean`, its lemma in `OperationResults.lean`, and `Term.lean` in both replay folders.
- What a provider may answer: `HostBoundary.lean`, and `WitnessCall.lean` in both replay folders.
- A statement form: `Evaluator.lean`, `RecordingSafety.lean`, and `Body.lean` in both replay folders.
