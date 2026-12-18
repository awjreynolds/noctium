import proofs.SDKScalarRefusal

/-! Join the production recorder and erased replay to ScalarWitness.claim.
The two requests to a pure provider have typed byte replies. We use the
recorder's fixed grants, empty initial journal, context and fuel 4096.
Static compiler admission and the emitted control check remain premises.
The projection below consumes the replay's own values in declared order.
It does not authenticate arbitrary reports, prove the frontend in general
or model provider errors, private persistence or settlement. -/
namespace Noctium.SDKScalarElaborationJoin

open Witness.Semantics SDKScalarRecording SDKScalarRefusal
open SDKScalarVerification (Request subject ledger accepted)
open SDKScalarControlElaboration (calls)

private def byte? (slot : BoundInput) : Option (Fin 256) :=
  match slot.value with
  | .scalar (.uint 255 n) => if h : n < 256 then some ⟨n, h⟩ else none
  | _ => none

/-- Require the recorded result, ordered schema, external arguments and all
seven canonical bytes. The quoted entry still checks the five replies. -/
def frame? (x seed : Fin 256) (report : ReplayReport) : Option EvalEnv := do
  guard report.matchesRecordedSource
  let .success (.scalar (.uint 255 result)) := report.execution.result | none
  guard (result == x.val)
  guard (report.completeInputs.map (fun i => (i.name, i.type, i.visibility)) ==
    subject.entry.circuit.inputs.map (fun i => (i.name, i.ty, i.visibility)))
  let [arg, key, a, b, c, d, e] ← report.completeInputs.mapM byte? | none
  guard (arg == x && key == seed)
  return (Request.mk arg key a b c d e).env

def replay (p : Provider) (x seed : Fin 256) : Except String ReplayReport := do
  let inv ← record p x seed
  replayInvocation {} 4096 ctx inv (inputs x seed)

def evaluate (p : Provider) (x seed old : Fin 256) : Option (EvalEnv × LedgerState) := do
  let report ← (replay p x seed).toOption
  let env ← frame? x seed report
  (subject.entry.run ctx env (ledger old)).toOption

private theorem byte_value (name : String) (ty : Ty) (vis : Visibility) (n : Fin 256) :
    byte? ⟨name, ty, vis, value n⟩ = some n := by
  simp [byte?, value, n.isLt]

theorem frame_exact (x seed : Fin 256) :
    frame? x seed (SDKScalarReplay.expected x seed) = some (request x seed).env := by
  have schema := (SDKScalarReplay.slot_identity x seed).2
  have layout : ((SDKScalarReplay.slots x seed).map (fun i => (i.name, i.type, i.visibility)) ==
      subject.entry.circuit.inputs.map (fun i => (i.name, i.ty, i.visibility))) = Bool.true := by
    rw [schema]
    with_unfolding_all rfl
  simp only [frame?, SDKScalarReplay.expected, layout, guard, ↓reduceIte,
    Bind.bind, Option.bind, Pure.pure]
  simp only [SDKScalarReplay.slots, List.mapM_cons, List.mapM_nil, byte_value, Bind.bind,
    Option.bind, Pure.pure, beq_self_eq_true, Bool.and_self]
  simp only [value, beq_self_eq_true, ↓reduceIte]
  rfl

variable (gates : SDKScalarReplay.checked = Bool.true)
  (control : Lean.Json) (ok : SDKScalarControl.checked control = Bool.true)
  (p : Provider) (x seed cache lookup : Fin 256)
  (cached : p cacheRequest = .value (value cache))
  (found : p (lookupRequest seed) = .value (value lookup))

private theorem ready_of_checked (h : SDKScalarReplay.checked = Bool.true) : ready = Bool.true := by
  simp only [SDKScalarReplay.checked, Bool.and_eq_true] at h
  exact h.1.1

include gates ok cached found in
/-- The recorder succeeds exactly when the entry on the corresponding
typed answers succeeds, for any prior public cell. -/
theorem recorder_iff (old : Fin 256) :
    (∃ inv, record p x seed = .ok inv ∧ ∃ result, inv.observation.result = .success result) ↔
    ∃ out after, subject.entry.run ctx (answers x seed cache lookup).env (ledger old) =
      .ok (out, after) := by
  simp only [SDKScalarRefusal.success_iff (ready_of_checked gates) control ok p x seed cache lookup
    cached found, SDKScalarControl.success_iff control ok, accepted ctx rfl]
  simp

include gates ok in
/-- Two source stages become one private value in the checked control.
The erased execution has no journal. Its own seven slots feed the quoted
entry, which returns the public byte and replaces total. -/
theorem completed (old : Fin 256)
    (overlay : p cacheRequest = .value (value 1))
    (matched : p (lookupRequest seed) = .value (value x)) :
    record p x seed = .ok (recordFor x seed) ∧
    (recordFor x seed).observation.journal = [("cache/last", value 1), ("cache/last", value x)] ∧
    (recordFor x seed).observation.stagedState = [("cache/last", value x)] ∧
    SDKScalarControl.run control (request x seed) =
      some (.completed (calls (request x seed)) [("cache/last", x)] x) ∧
    replay p x seed = .ok (SDKScalarReplay.expected x seed) ∧
    (SDKScalarReplay.expected x seed).execution.journal = [] ∧
    (SDKScalarReplay.expected x seed).execution.stagedState = [] ∧
    evaluate p x seed old = some ([("result", .uint 255 x.val)], ledger x) := by
  have valid : (request x seed).valid := ⟨rfl, rfl, rfl, rfl, rfl⟩
  have done := SDKScalarControl.successful_observation control ok _ valid
  rw [SDKScalarControl.successful_journal_is_latest_stage _ valid] at done
  have exactReport : replay p x seed = .ok (SDKScalarReplay.expected x seed) :=
    SDKScalarReplay.record_then_replay gates p x seed overlay matched
  refine ⟨recorded (ready_of_checked gates) p x seed overlay matched, rfl, rfl,
    done, exactReport, rfl, rfl, ?_⟩
  have evaluated := (accepted ctx rfl (request x seed) old _ _).mpr ⟨valid, rfl, rfl⟩
  simp only [evaluate, exactReport, Except.toOption, Bind.bind, Option.bind, frame_exact, evaluated]
  rfl

private theorem denied (r : Request) (old : Fin 256) (bad : ¬ r.valid) :
    ¬ ∃ out after, subject.entry.run ctx r.env (ledger old) = .ok (out, after) := by
  rintro ⟨out, after, ran⟩
  exact bad ((accepted ctx rfl r old out after).mp ran).1

include gates ok cached in
/-- An invalid overlay read stops before any event. The first callback
remains pending in control and the failed replay has no matching tape. -/
theorem cache_refused (old : Fin 256) (bad : cache ≠ 1) :
    let r := answers x seed cache lookup
    SDKScalarControl.run control r =
      some (.waiting ((calls r).take 1) SDKScalarControl.afterFirstStage "read-after-stage") ∧
    replay p x seed = .ok (replayFailure exhausted [] Bool.false) ∧
    evaluate p x seed old = none ∧
    ¬ ∃ out after, subject.entry.run ctx r.env (ledger old) = .ok (out, after) := by
  have fail : replay p x seed = .ok (replayFailure exhausted [] Bool.false) :=
    cache_replay gates p x seed cache bad cached
  refine ⟨(cache_refusal (ready_of_checked gates) control ok p x seed cache lookup bad cached).2.2.1,
    fail, ?_, denied _ old (fun valid => bad valid.1)⟩
  rw [evaluate, fail]
  rfl

include gates ok found in
/-- With a matching cache, a bad lookup replays the assertion failure.
The match bit is true. Neither the complete tape nor the match suffices. -/
theorem lookup_refused (old : Fin 256) (overlay : p cacheRequest = .value (value 1))
    (bad : lookup ≠ x) :
    let r := answers x seed 1 lookup
    SDKScalarControl.run control r = some (.failed (calls r)) ∧
    replay p x seed = .ok (replayFailure lookupError (tape lookup seed) Bool.true) ∧
    evaluate p x seed old = none ∧
    ¬ ∃ out after, subject.entry.run ctx r.env (ledger old) = .ok (out, after) := by
  have fail : replay p x seed = .ok (replayFailure lookupError (tape lookup seed) Bool.true) :=
    lookup_replay gates p x seed lookup overlay found bad
  refine ⟨(lookup_refusal (ready_of_checked gates) control ok p x seed lookup overlay found bad).2.2.1,
    fail, ?_, denied _ old (fun valid => bad valid.2.2.2.1)⟩
  rw [evaluate, fail]
  rfl

include gates ok cached found in
/-- The complete recorder → replay → quoted entry path and the direct
entry on typed replies have the same successes, results and public ledger.
Refusal compares absence of success, not equality of error messages. -/
theorem evaluate_iff (old : Fin 256) (out : EvalEnv) (after : LedgerState) :
    evaluate p x seed old = some (out, after) ↔
      subject.entry.run ctx (answers x seed cache lookup).env (ledger old) = .ok (out, after) := by
  by_cases overlay : cache = 1
  · subst cache
    by_cases same : lookup = x
    · subst lookup
      obtain ⟨_, _, _, _, _, _, _, exactResult⟩ := completed gates control ok p x seed old cached found
      rw [exactResult, accepted ctx rfl]
      simp [answers, Request.valid, eq_comm]
    · obtain ⟨_, _, fail, noResult⟩ := lookup_refused gates control ok p x seed lookup found old cached same
      rw [fail]
      exact iff_of_false (by simp) (fun ran => noResult ⟨out, after, ran⟩)
  · obtain ⟨_, _, fail, noResult⟩ := cache_refused gates control ok p x seed cache lookup cached old overlay
    rw [fail]
    exact iff_of_false (by simp) (fun ran => noResult ⟨out, after, ran⟩)

end Noctium.SDKScalarElaborationJoin
