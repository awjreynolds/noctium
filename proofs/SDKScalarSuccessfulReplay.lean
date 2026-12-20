import proofs.SDKScalarTape
import proofs.SDKScalarFinality

namespace Noctium.SDKScalarSuccessfulReplay

open Witness.Semantics SDKScalarRecording SDKScalarABI SDKScalarFinality
open SDKScalarVerification (Request)

/-- The host supplies five independent replies. A frozen claim has a pure
provider witness whose actual recording and exact replay project to the
same frame. No purity assumption on the host is needed. -/
theorem frozen_replay_iff (gates : SDKScalarReplay.checked = Bool.true)
    (control : Lean.Json) (ok : SDKScalarControl.checked control = Bool.true)
    (h : SDKScalarHostInputs.Invocation) (r : Request) :
    ((SDKScalarHostInputs.project h >>= decode) = some r ∧
      frozen control r = some (expectedBatch r)) ↔
    ∃ (p : Provider) (inv : RecordedInvocation) (report : ReplayReport),
      SDKScalarRefusal.record p r.expected r.seed = .ok inv ∧
      replayInvocation {} 4096 ctx inv (inputs r.expected r.seed) = .ok report ∧
      report = SDKScalarReplay.expected r.expected r.seed ∧
      SDKScalarHostInputs.project h = SDKScalarTape.frame r.expected r.seed inv.observation.tape ∧
      SDKScalarTape.frame r.expected r.seed inv.observation.tape =
        SDKScalarTape.frame r.expected r.seed report.execution.tape ∧
      SDKScalarTape.frame r.expected r.seed report.execution.tape = some (encode r) := by
  have readyOK : ready = Bool.true := by
    simp only [SDKScalarReplay.checked, Bool.and_eq_true] at gates
    exact gates.1.1
  rw [SDKScalarHostInputs.decode_iff, ← SDKScalarHostInputs.project_iff, frozen_iff]
  constructor
  · rintro ⟨host, _, valid, _⟩
    refine ⟨oracle r.expected, recordFor r.expected r.seed, _,
      (realizable readyOK _ _).1, SDKScalarReplay.exact_replay gates _ _, rfl, ?_, rfl, ?_⟩
    all_goals
      obtain ⟨x, seed, staged, first, a, second, b⟩ := r
      change staged = 1 ∧ first = 1 ∧ second = 1 ∧ a = x ∧ b = x at valid
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := valid
      first | exact host | rfl
  · rintro ⟨_, inv, _, _, _, rfl, host, equal, projected⟩
    have encoded : encode (request r.expected r.seed) = encode r :=
      Option.some.inj ((SDKScalarTape.tape_frame r.expected r.seed r.expected).symm.trans projected)
    have same : request r.expected r.seed = r := by
      exact Option.some.inj ((roundtrip _).symm.trans ((congrArg decode encoded).trans (roundtrip _)))
    refine ⟨host.trans (equal.trans projected), ok, ?_, rfl⟩
    exact same ▸ (show (request r.expected r.seed).valid from ⟨rfl, rfl, rfl, rfl, rfl⟩)

end Noctium.SDKScalarSuccessfulReplay
