import proofs.SDKScalarStagedRefusal

/-! A wrong first cache reply leaves a diagnostic stage in the recorder
and an invocation-local write in control. Neither path publishes a batch. -/
namespace Noctium.SDKScalarAssertionRecording

open Witness.Semantics SDKScalarRecording SDKScalarRefusal
open SDKScalarElaborationJoin (replay)
open SDKScalarStagedRefusal (afterWitness)
open SDKScalarFinality (frozen handoff waiting_refused)

/-- Recording stops before adding an event. Control keeps the attempted
call and its local write. Replay cannot advance preparation. Even a direct
handoff with an arbitrary candidate preserves the store. No lookup runs. -/
theorem cache_before_handoff (gates : SDKScalarReplay.checked = Bool.true)
    (control : Lean.Json) (ok : SDKScalarControl.checked control = Bool.true)
    (p : Provider) (x seed cache lookup old : Fin 256)
    (bad : cache ≠ 1) (cached : p cacheRequest = .value (value cache))
    (candidate : SDKFinality.Candidate) (store : SDKJournal.Store) :
    let r := answers x seed cache lookup
    record p x seed = .ok (refusal x seed cacheError []) ∧
    ¬ boundary p x seed ∧
    SDKScalarControl.run control r = some (.waiting
      [("read-after-stage", "cache", .key "cache/last")] [("cache/last", 1)] "read-after-stage") ∧
    (SDKScalarControl.run control r).map SDKScalarControl.Outcome.invocationWrites =
      some [("cache/last", 1)] ∧
    replay p x seed = .ok (replayFailure exhausted [] Bool.false) ∧
    afterWitness p x seed old (fun _ => handoff control r candidate store) = none ∧
    frozen control r = none ∧
    handoff control r candidate store = ⟨store, none, Bool.false⟩ := by
  have ready : SDKScalarRecording.ready = Bool.true := by
    simp only [SDKScalarReplay.checked, Bool.and_eq_true] at gates
    exact gates.1.1
  obtain ⟨recorded, denied, waiting, _⟩ :=
    cache_refusal ready control ok p x seed cache lookup bad cached
  have failed : replay p x seed = .ok (replayFailure exhausted [] Bool.false) :=
    cache_replay gates p x seed cache bad cached
  dsimp only
  refine ⟨recorded, denied, waiting, ?_, failed, ?_, ?_,
    waiting_refused control _ candidate store waiting⟩
  · rw [waiting]
    rfl
  · rw [afterWitness, SDKScalarElaborationJoin.evaluate, failed]
    rfl
  · rw [frozen, waiting]

end Noctium.SDKScalarAssertionRecording
