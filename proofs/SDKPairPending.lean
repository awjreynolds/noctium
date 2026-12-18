import proofs.SDKPairProvider

/-! Model the selected one-callback control session after deserialization.
The pending request and its host session agree, and the required resources
and host grants are available. The observer tracks the control phase and
invocation-local journal. Persisting the journal is outside this scope. -/
namespace Noctium.SDKPairPending

open Lean
open SDKPairWitnessVerification (Pair Request)
open SDKPairWitnessControl (Fields Journal fields interpret)
open SDKPairABI (pairRoute encodePair decodePair)

structure Correlation where
  protocolVersion : Nat
  requestId : String
  attemptId : String
  operation : String
  capability : String
  schema : String
  deriving DecidableEq

structure Pending where
  requestId : UInt64
  attemptId : String
  schema : String
  expected : Fin 256
  request : Pair

/-- Comparing the ID to its UInt64 spelling enforces the canonical decimal
form along with the ordinary request and attempt correlation. -/
def Pending.correlation (p : Pending) : Correlation :=
  ⟨2, toString p.requestId, p.attemptId, pairRoute.operation, pairRoute.capability, p.schema⟩

structure Response where
  correlation : Correlation
  outcome : String
  value : Option Json
  error : Option String

def valueResponse (p : Pending) (raw : Json) : Response :=
  ⟨p.correlation, "value", some raw, none⟩

def failureResponse (p : Pending) : Response :=
  ⟨p.correlation, "error", none, some "provider_failed"⟩

private def objectSize (raw : Json) (size : Nat) : _root_.Bool :=
  raw.getObj?.toOption.any (·.size == size)

/-- The ABI projection checks the required members. Rust's aggregate decoder
also checks exact key sets at each object, with field order in the array. -/
def decodeReply (raw : Json) : Option Pair := do
  let answer ← decodePair raw
  let entries ← (← (raw.getObjVal? "fields").toOption).getArr?.toOption
  let [amount, okay] := entries.toList | none
  let amountValue ← (amount.getObjVal? "value").toOption
  let okayValue ← (okay.getObjVal? "value").toOption
  guard (objectSize raw 3 && objectSize amount 2 && objectSize okay 2 &&
    objectSize amountValue 3 && objectSize okayValue 2)
  return answer

theorem reply_roundtrip (answer : Pair) : decodeReply (encodePair answer) = some answer := by
  unfold decodeReply
  rw [SDKPairABI.pair_roundtrip]
  with_unfolding_all rfl

inductive Admission where
  | providerFailed
  | value (answer : Pair)

def responseOutcome (response : Response) : Option Admission :=
  match response.outcome, response.value, response.error with
  | "error", none, some "provider_failed" => some .providerFailed
  | "value", some raw, none => (decodeReply raw).map Admission.value
  | _, _, _ => none

def admit (p : Pending) (response : Response) : Option Admission :=
  if response.correlation = p.correlation then responseOutcome response else none

inductive Failure where
  | providerFailed
  | invalidReply

inductive State where
  | waiting (p : Pending)
  | ready (p : Pending) (answer : Pair)
  | failed (reason : Failure)
  | completed (result : Fields) (writes : Journal)

inductive ResumeStatus where
  | rejected
  | ready
  | failed

def status : State → String
  | .waiting _ => "need_host"
  | .ready .. => "ready"
  | .failed _ => "failed"
  | .completed .. => "completed"

def State.pending : State → Option Pending
  | .waiting p => some p
  | _ => none

def State.journal : State → Journal
  | .completed _ writes => writes
  | _ => []

def State.disclosed : State → Option Fields
  | .completed result _ => some result
  | _ => none

def resume (state : State) (response : Response) : ResumeStatus × State :=
  match state with
  | .waiting p =>
    match admit p response with
    | some .providerFailed => (.failed, .failed .providerFailed)
    | some (.value answer) => (.ready, .ready p answer)
    | none => (.rejected, state)
  | _ => (.rejected, state)

/-- The ready step checks the two source assertions before disclosure or
staging. Waiting and terminal phases return the existing state. -/
def advance : State → State
  | .ready p answer =>
    if answer.amount = p.expected ∧ answer.okay = Bool.true then
      .completed (fields answer) [("cache/last", answer.amount)]
    else .failed .invalidReply
  | state => state

def resumes (initial : State) (responses : List Response) : State :=
  responses.foldl (fun state response => (resume state response).2) initial

theorem rejected_iff (p : Pending) (response : Response) :
    resume (.waiting p) response = (.rejected, .waiting p) ↔ admit p response = none := by
  cases h : admit p response with
  | none => simp [resume, h]
  | some admitted => cases admitted <;> simp [resume, h]

theorem mismatch_rejected (p : Pending) (response : Response)
    (different : response.correlation ≠ p.correlation) :
    resume (.waiting p) response = (.rejected, .waiting p) := by
  apply (rejected_iff _ _).mpr
  simp [admit, different]

theorem malformed_rejected (p : Pending) (response : Response)
    (malformed : responseOutcome response = none) :
    resume (.waiting p) response = (.rejected, .waiting p) := by
  apply (rejected_iff _ _).mpr
  simp [admit, malformed]

theorem rejected_prefix (p : Pending) (responses : List Response)
    (rejected : ∀ response ∈ responses, admit p response = none) :
    resumes (.waiting p) responses = .waiting p := by
  induction responses with
  | nil => rfl
  | cons first rest ih =>
    have stayed := (rejected_iff p first).mpr (rejected first (List.mem_cons_self ..))
    change resumes (resume (.waiting p) first).2 rest = .waiting p
    rw [stayed]
    exact ih (fun response inside => rejected response (List.mem_cons_of_mem _ inside))

theorem provider_failure_terminal (p : Pending) :
    resume (.waiting p) (failureResponse p) = (.failed, .failed .providerFailed) ∧
      advance (.failed .providerFailed) = .failed .providerFailed ∧
      (State.failed .providerFailed).journal = [] := by
  simp [resume, admit, failureResponse, responseOutcome, advance, State.journal]

theorem value_ready (p : Pending) (raw : Json) (answer : Pair)
    (decoded : decodeReply raw = some answer) :
    resume (.waiting p) (valueResponse p raw) = (.ready, .ready p answer) ∧
      (State.ready p answer).journal = [] := by
  simp [resume, admit, valueResponse, responseOutcome, decoded, State.journal]

theorem late_rejected (state : State) (consumed : state.pending = none) (response : Response) :
    resume state response = (.rejected, state) := by
  cases state <;> simp_all [State.pending, resume]

theorem late_prefix (state : State) (consumed : state.pending = none) (responses : List Response) :
    resumes state responses = state := by
  induction responses with
  | nil => rfl
  | cons first rest ih =>
    change resumes (resume state first).2 rest = state
    rw [late_rejected state consumed first]
    exact ih

theorem advance_observation (p : Pending) (answer : Pair) :
    let r : Request := ⟨p.expected, p.request, answer⟩
    let final := advance (.ready p answer)
    final.disclosed = (interpret r).disclosed ∧ final.journal = (interpret r).writes ∧
      (status final = "completed" ↔ r.valid) ∧ final.pending = none := by
  let r : Request := ⟨p.expected, p.request, answer⟩
  change (advance (.ready p answer)).disclosed = (interpret r).disclosed ∧
    (advance (.ready p answer)).journal = (interpret r).writes ∧
    (status (advance (.ready p answer)) = "completed" ↔ r.valid) ∧
    (advance (.ready p answer)).pending = none
  by_cases valid : r.valid
  · have done : answer.amount = p.expected ∧ answer.okay = Bool.true := valid
    rw [SDKPairWitnessControl.successful r valid]
    simp [advance, done, State.disclosed, State.journal, State.pending, status, fields, r,
      SDKPairWitnessVerification.Request.valid]
  · have denied : ¬ (answer.amount = p.expected ∧ answer.okay = Bool.true) := valid
    rw [SDKPairWitnessControl.refused r valid]
    simp [advance, denied, State.disclosed, State.journal, State.pending, status, valid]

/-- Rejections before the canonical reply and any later responses leave the
same ready state and terminal observation as the isolated typed reply. -/
theorem eventual_journal (p : Pending) (answer : Pair) (before afterReady afterAdvance : List Response)
    (rejected : ∀ response ∈ before, admit p response = none) :
    let r : Request := ⟨p.expected, p.request, answer⟩
    let ready := resumes (resumes (.waiting p) before) (valueResponse p (encodePair answer) :: afterReady)
    let final := resumes (advance ready) afterAdvance
    ready = .ready p answer ∧ final.disclosed = (interpret r).disclosed ∧
      final.journal = (interpret r).writes ∧ (status final = "completed" ↔ r.valid) := by
  dsimp only
  rw [rejected_prefix p before rejected]
  have accepted := (value_ready p _ answer (reply_roundtrip answer)).1
  have ready :
      resumes (.waiting p) (valueResponse p (encodePair answer) :: afterReady) = .ready p answer := by
    change resumes (resume (.waiting p) (valueResponse p (encodePair answer))).2 afterReady = _
    rw [accepted]
    exact late_prefix _ rfl _
  rw [ready, late_prefix _ (advance_observation p answer).2.2.2]
  exact ⟨rfl, (advance_observation p answer).1, (advance_observation p answer).2.1,
    (advance_observation p answer).2.2.1⟩

open SDKPairProvider

set_option pp.fullNames true
set_option pp.funBinderTypes true

run_cmd do
  let mut rows := #[]
  for root in [``source_schedule, ``erased_schedule, ``source_observation, ``erased_observation,
      ``decoded_observation, ``decoded_observers_iff,
      ``reply_roundtrip, ``rejected_iff, ``mismatch_rejected,
      ``malformed_rejected, ``rejected_prefix, ``provider_failure_terminal,
      ``value_ready, ``late_rejected, ``late_prefix,
      ``advance_observation, ``eventual_journal] do
    let .thmInfo info ← getConstInfo root | throwError "expected a theorem {root}"
    let axioms ← Lean.collectAxioms root
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unapproved axiom {ax} in {root}"

    let proposition ← Elab.Command.liftTermElabM do
      return (← Meta.ppExpr info.type).pretty
    rows := rows.push (Json.mkObj [("declaration", toJson root.toString),
      ("proposition", toJson proposition), ("axioms", toJson (axioms.map Name.toString))])
  IO.println (Json.mkObj [("schemaVersion", toJson (1 : Nat)), ("evidence", Json.arr rows)]).compress

end Noctium.SDKPairPending
