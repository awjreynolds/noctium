import proofs.SDKScalarElaborationJoin
import proofs.SDKScalarStatement

/-! For the fixed ScalarWitness operation, bind a candidate processor tape to
the private slots of a successful production replay. The 22 public fields
alone leave the choice of a bounded seed open. The comparison needs the
private tape, the recorder's context and two pure typed provider replies.
It assumes checked artifacts and an externally supplied header. It proves
neither that a particular provider ran nor that a proof or ledger is valid. -/
namespace Noctium.SDKScalarStatementJoin

open Lean Verification NativeRelation Witness.Semantics
open SDKScalarRecording SDKScalarStatement SDKScalarElaborationJoin
open SDKScalarVerification (embed ledger)
open ImpactCallStatement (Header)

private def scalarByte? (slot : BoundInput) : Option Scalar :=
  match slot.value with
  | .scalar (.uint 255 n) => if h : n < 256 then some (embed ⟨n, h⟩) else none
  | _ => none

def privateTape? (x seed : Fin 256) (report : ReplayReport) : Option (List Scalar) := do
  let _ ← frame? x seed report
  (report.completeInputs.filter fun slot => slot.visibility == .private).mapM scalarByte?

def recordedTape (p : Provider) (x seed : Fin 256) : Option (List Scalar) := do
  let report ← (replay p x seed).toOption
  privateTape? x seed report

def linked (p : Provider) (x seed : Fin 256) (header : Header)
    (supplied proposed : Scalar) (t : Transcript) : _root_.Bool :=
  decide (recordedTape p x seed = some t.privateTape) &&
    checkTranscript header (embed x) supplied proposed t

def transcript (header : Header) (x seed : Fin 256) : Transcript :=
  ⟨SDKScalarRelation.slots (embed x) (embed seed), [embed x],
    (SDKScalarRelation.groups (embed x)).flatten, fields header (embed x)⟩

private theorem scalar_byte (name : String) (n : Fin 256) :
    scalarByte? ⟨name, .uint 255, .private, value n⟩ = some (embed n) := by
  simp [scalarByte?, value, n.isLt]

/-- Filter the actual bound inputs in their original order, after checking
the entire external and private frame, including names and visibility. -/
theorem tape_exact (x seed : Fin 256) :
    privateTape? x seed (SDKScalarReplay.expected x seed) =
      some (SDKScalarRelation.slots (embed x) (embed seed)) := by
  rw [privateTape?, frame_exact]
  simp only [SDKScalarReplay.expected, SDKScalarReplay.slots, List.filter_cons,
    show (Visibility.public == Visibility.private) = Bool.false from rfl,
    show (Visibility.private == Visibility.private) = Bool.true from rfl, Bool.false_eq_true,
    ↓reduceIte, List.filter_nil, List.mapM_cons, List.mapM_nil,
    scalar_byte, Bind.bind, Option.bind, Pure.pure]
  rfl

variable (gates : SDKScalarReplay.checked = Bool.true) (p : Provider)
  (x seed cache lookup : Fin 256)
  (cached : p cacheRequest = .value (value cache))
  (found : p (lookupRequest seed) = .value (value lookup))

include gates cached found in
theorem tape_iff (tape : List Scalar) :
    recordedTape p x seed = some tape ↔ cache = 1 ∧ lookup = x ∧
      tape = SDKScalarRelation.slots (embed x) (embed seed) := by
  by_cases overlay : cache = 1
  · subst cache
    by_cases good : lookup = x
    · subst lookup
      have done : replay p x seed = .ok (SDKScalarReplay.expected x seed) :=
        SDKScalarReplay.record_then_replay gates p x seed cached found
      rw [recordedTape, done]
      simp [Except.toOption, tape_exact, eq_comm]
    · have failed : replay p x seed = .ok (SDKScalarRefusal.replayFailure
          SDKScalarRefusal.lookupError (SDKScalarRecording.tape lookup seed) Bool.true) :=
        SDKScalarRefusal.lookup_replay gates p x seed lookup cached found good
      have empty : recordedTape p x seed = none := by rw [recordedTape, failed]; rfl
      simp [empty, good]
  · have failed : replay p x seed = .ok (SDKScalarRefusal.replayFailure
        SDKScalarRefusal.exhausted [] Bool.false) :=
      SDKScalarRefusal.cache_replay gates p x seed cache overlay cached
    have empty : recordedTape p x seed = none := by rw [recordedTape, failed]; rfl
    simp [empty, overlay]

theorem transcript_ok (header : Header) (x seed : Fin 256) :
    checkTranscript header (embed x) (embed x) (embed x) (transcript header x seed) = Bool.true := by
  simp [checkTranscript, SDKScalarReconstruction.checkInputs, transcript, SDKScalarRelation.slots,
    show (embed x).val < 256 from x.isLt, show (embed seed).val < 256 from seed.isLt]

include gates cached found in
theorem linked_iff (header : Header) (supplied proposed : Scalar) (t : Transcript) :
    linked p x seed header supplied proposed t = Bool.true ↔
      cache = 1 ∧ lookup = x ∧ supplied = embed x ∧ proposed = embed x ∧
      t = transcript header x seed := by
  rw [linked, Bool.and_eq_true, decide_eq_true_eq, tape_iff gates p x seed cache lookup cached found]
  constructor
  · rintro ⟨⟨a, b, tape⟩, passed⟩
    simp only [checkTranscript, tape, SDKScalarReconstruction.checkInputs, SDKScalarRelation.slots,
      Bool.and_eq_true, decide_eq_true_eq] at passed
    obtain ⟨⟨_, _, _, g, w⟩, out, input, statement⟩ := passed
    refine ⟨a, b, g, w, ?_⟩
    cases t
    simp_all only [transcript]
  · rintro ⟨a, b, rfl, rfl, rfl⟩
    exact ⟨⟨a, b, rfl⟩, transcript_ok _ _ _⟩

open SDKScalarImpact

include gates cached found in
/-- Bind the same source invocation and its raw private inputs to the
decoded successor, read tape, operation groups and every transcript split.
The entering byte is an external ledger premise. -/
theorem decoded_iff (control : Json) (ok : SDKScalarControl.checked control = Bool.true)
    (plan call : Json) (matched : Matches plan) (checked : SDKScalarRelation.checked call = Bool.true)
    (hash : Hash) (header : Header) (old : Fin 256) (supplied proposed : Scalar) (t : Transcript) :
    linked p x seed header supplied proposed t = Bool.true ↔
      SDKScalarElaborationJoin.evaluate p x seed old =
        some ([("result", .uint 255 x.val)], ledger x) ∧
      t.privateTape = (request x seed).privateFields ∧
      ∃ after ops,
        Accepted plan call hash (embed x) (embed old) supplied proposed t.privateTape after ∧
        after = successor (embed x) ∧
        ImpactPlanAgreement.evaluatePlan 2 context (environment supplied proposed) plan = some ops ∧
        t.publicOutputs = after.reads.map NativeState.Cell.value ∧
        t.publicInputs = (ops.map ImpactStatementScalar.opFields).flatten ∧
        ∀ parts, Partitioned parts ops →
          ImpactCallStatement.publicInputs ImpactStatementScalar.opFields header parts = some t.statement := by
  rw [linked, Bool.and_eq_true, decide_eq_true_eq, tape_iff gates p x seed cache lookup cached found,
    check_iff plan call matched checked hash header (embed x) (embed old) supplied proposed,
    evaluate_iff gates control ok p x seed cache lookup cached found, SDKScalarVerification.accepted ctx rfl]
  constructor
  · rintro ⟨⟨rfl, rfl, same⟩, after, ops, ran, rest⟩
    have final := (SDKScalarReconstruction.accepted_raw_iff plan call matched checked hash _ _ _ _ _ _).mp ran
    exact ⟨⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩, same, after, ops, ran, final.2.2.2.2, rest⟩
  · rintro ⟨⟨valid, _⟩, same, after, ops, ran, _, rest⟩
    exact ⟨⟨valid.1, valid.2.2.2.1, same⟩, after, ops, ran, rest⟩

include gates in
/-- Even a valid alternate processor tape with the same 22 public fields
does not match this source invocation if its private seed differs. -/
theorem seed_scope (header : Header) (other : Fin 256) :
    let t := transcript header x other
    t.statement = (transcript header x seed).statement ∧
    checkTranscript header (embed x) (embed x) (embed x) t = Bool.true ∧
    (linked (oracle x) x seed header (embed x) (embed x) t = Bool.true ↔ other = seed) := by
  refine ⟨rfl, transcript_ok _ _ _, ?_⟩
  rw [linked_iff gates (oracle x) x seed 1 x rfl rfl]
  constructor
  · rintro ⟨_, _, _, _, equal⟩
    have same : embed other = embed seed :=
      (List.cons.inj (congrArg SDKScalarStatement.Transcript.privateTape equal)).1
    exact Fin.ext (congrArg (fun n : Scalar => n.val) same)
  · rintro rfl
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩

end Noctium.SDKScalarStatementJoin
