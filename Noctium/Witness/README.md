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

Start with `Semantics.lean` for the model, with `RecordReplay.lean` for the theorem. [The page of the folder](Semantics/README.md) names each part.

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
