import proofs.SDKInitializerOperation
import proofs.SDKConstructorInspectOperation

/-! Join the two decoded relations on the actual machine, without assuming
that the initializer and the inspection were given the same amount. -/
namespace Noctium.SDKInitializerInspection

open Lean Verification NativeRelation SDKInitializerRelation
open NativeState (Machine sized)
open SDKConstructorInspectImpact
open SDKConstructorInspectVerification (native_iff ReturnMatches result ledger subject inputs)

def Trace (raw call : Json) (hash : Hash) (args : Arguments) (allow : _root_.Bool)
    (obs : Observation) (after : Machine) : Prop :=
  ∃ amount spent,
    initializeState raw args = some (initial (embed amount) spent) ∧
    Accepted raw call hash allow amount spent obs after

theorem slots_initial (n : Fin 65536) : slots n = initial (embed n) Bool.false := by
  have same : scalar n.val = embed n := Fin.ext (scalar_no_wrap _ (embed n).isLt)
  unfold slots
  rw [same]
  rfl

theorem trace_iff (raw call : Json) (ok : checked raw = Bool.true) (matched : Matches raw)
    (circuit : SDKConstructorInspectRelation.checked call = Bool.true)
    (hash : Hash) (args : Arguments) (allow : _root_.Bool) (obs : Observation) (after : Machine) :
    Trace raw call hash args allow obs after ↔
      ∃ seed : Fin 65536, args = arguments seed.val ∧ allow = Bool.true ∧
        obs = observed seed ∧ after = successor (embed seed) := by
  constructor
  · rintro ⟨amount, spent, init, accepted⟩
    obtain ⟨seed, encoded, state⟩ := (initialize_iff raw ok _ _).mp init
    obtain ⟨rfl, rfl, rfl, _, rfl⟩ := (native_iff raw call matched circuit hash _ _ _ _ _).mp accepted
    rw [slots_initial] at state
    simp [initial, stored, sized] at state
    have same : amount = seed := Fin.ext (congrArg (fun x : Scalar => x.val) state)
    subst amount
    exact ⟨seed, encoded, rfl, rfl, rfl⟩
  · rintro ⟨seed, rfl, rfl, rfl, rfl⟩
    exact ⟨seed, Bool.false, (initialize_iff raw ok _ _).mpr ⟨seed, rfl, (slots_initial seed).symm⟩,
      (native_iff raw call matched circuit hash _ _ _ _ _).mpr ⟨rfl, rfl, rfl, rfl, rfl⟩⟩

variable {raw call : Json} (ok : checked raw = Bool.true) (matched : Matches raw)
    (circuit : SDKConstructorInspectRelation.checked call = Bool.true)
    {hash : Hash} {args : Arguments} {allow : _root_.Bool} {obs : Observation} {after : Machine}

include ok matched circuit

/-- The observed amount must be the parsed constructor input, even when the
inspection supplies its own plan environment and read witnesses. -/
theorem seed_bound (success : Trace raw call hash args allow obs after) :
    readSeed plan.parameter args = some obs.planAmount := by
  obtain ⟨seed, encoded, _, rfl, _⟩ :=
    (trace_iff raw call ok matched circuit hash args allow obs after).mp success
  exact (readSeed_iff args seed).mpr encoded

theorem crossed_seed_rejected (seed : Fin 65536)
    (parsed : readSeed plan.parameter args = some seed) (different : seed ≠ obs.planAmount) :
    ¬ Trace raw call hash args allow obs after := by
  intro success
  exact different (Option.some.inj (parsed.symm.trans (seed_bound ok matched circuit success)))

/-- An accepted trace determines both source results. A second inspection
fails in the source and decoded models, with arbitrary new witnesses. -/
theorem source_and_spent (ctx : EvalContext) (modulus : ctx.modulus = Field.modulus)
    (success : Trace raw call hash args allow obs after) :
    let seed := obs.planAmount
    SDKInitializerVerification.evaluate ctx seed.val = .ok (ledger seed Bool.false) ∧
    subject.entry.run ctx (inputs allow) (ledger seed Bool.false) =
      .ok (result seed, ledger seed Bool.true) ∧
    ReturnMatches (result seed) obs.returns ∧
    after = successor (embed seed) ∧
    subject.entry.run ctx (inputs Bool.true) (ledger seed Bool.true) =
      .error "state transition guard failed" ∧
    ∀ nextHash nextAllow nextObs nextAfter,
      ¬ Accepted raw call nextHash nextAllow seed Bool.true nextObs nextAfter := by
  obtain ⟨seed, _, rfl, rfl, rfl⟩ :=
    (trace_iff raw call ok matched circuit hash args allow obs after).mp success
  have init := (SDKInitializerVerification.accepted ctx modulus seed.val
    (ledger seed Bool.false)).mpr ⟨seed, rfl, rfl⟩
  obtain ⟨_, first, again⟩ := SDKInitializerVerification.inspect_once ctx modulus seed _ init
  exact ⟨init, first, rfl, rfl, again, fun h a =>
    SDKConstructorInspectVerification.no_second_inspection raw call matched circuit h a seed⟩

/-- The inspection recipient sees a public amount on success and one
undifferentiated refusal otherwise. This excludes deployment observations. -/
def inspectionRelease (args : Arguments) (allow : _root_.Bool) : Option (Fin 65536) :=
  if allow then readSeed plan.parameter args else none

theorem release_trace (n : Fin 65536) :
    inspectionRelease args allow = some n ↔
      Trace raw call hash args allow (observed n) (successor (embed n)) := by
  constructor
  · intro released
    cases allow with
    | «false» => simp [inspectionRelease] at released
    | «true» =>
      exact (trace_iff raw call ok matched circuit hash _ _ _ _).mpr
        ⟨n, (readSeed_iff args n).mp released, rfl, rfl, rfl⟩
  · intro success
    have parsed := seed_bound ok matched circuit success
    obtain ⟨_, _, rfl, _, _⟩ := (trace_iff raw call ok matched circuit hash _ _ _ _).mp success
    exact parsed

/-- Equal authorized inspection releases characterize equality of the
entire success relation, including all read witnesses and successor slots.
An empty relation represents refusal, without a reason or a timing trace. -/
theorem inspection_two_run (otherHash : Hash) (otherArgs : Arguments)
    (otherAllow : _root_.Bool) :
    inspectionRelease args allow = inspectionRelease otherArgs otherAllow ↔
      ∀ view state, Trace raw call hash args allow view state ↔
        Trace raw call otherHash otherArgs otherAllow view state := by
  constructor
  · intro same view state
    have transfer : ∀ {h h' : Hash} {a a' : Arguments} {b b' : _root_.Bool},
        inspectionRelease a b = inspectionRelease a' b' →
        Trace raw call h a b view state → Trace raw call h' a' b' view state := by
      intro h h' a a' b b' eq success
      obtain ⟨n, _, _, rfl, rfl⟩ := (trace_iff raw call ok matched circuit h _ _ _ _).mp success
      apply (release_trace ok matched circuit n).mp
      rw [← eq]
      exact (release_trace ok matched circuit n).mpr success
    exact ⟨transfer same, transfer same.symm⟩
  · intro same
    have agree : ∀ n, inspectionRelease args allow = some n ↔
        inspectionRelease otherArgs otherAllow = some n := fun n =>
      (release_trace (hash := hash) ok matched circuit n).trans
        ((same _ _).trans (release_trace (hash := otherHash) ok matched circuit n).symm)
    cases left : inspectionRelease args allow with
    | some n => exact ((agree n).mp left).symm
    | none =>
      cases right : inspectionRelease otherArgs otherAllow with
      | none => rfl
      | some n => exact left.symm.trans ((agree n).mpr right)

omit ok matched circuit

abbrev Outcome := Except String EvalEnv

/-- Each request is a separate source transaction. A refusal retains the
previous ledger and the next request still runs. -/
def history (ctx : EvalContext) (state : LedgerState) :
    List _root_.Bool → List Outcome × LedgerState
  | [] => ([], state)
  | request :: rest =>
    match subject.entry.run ctx (inputs request) state with
    | .error reason =>
      let tail := history ctx state rest
      (.error reason :: tail.1, tail.2)
    | .ok (out, next) =>
      let tail := history ctx next rest
      (.ok out :: tail.1, tail.2)

def denied (request : _root_.Bool) : Outcome :=
  if request then .error "state transition guard failed" else .error "circuit constraint failed"

/-- After a success no suffix changes either cell. The public assertion
still takes priority over the spent guard. -/
theorem spent_history (ctx : EvalContext) (modulus : ctx.modulus = Field.modulus)
    (n : Fin 65536) (requests : List _root_.Bool) :
    history ctx (ledger n Bool.true) requests =
      (requests.map denied, ledger n Bool.true) := by
  induction requests with
  | nil => rfl
  | cons a rest ih =>
    rw [history, SDKConstructorInspectVerification.inspect_result ctx modulus]
    cases a <;> simp [ih, denied]

/-- Any denied prefix rolls back, then the first permitted call returns
the constructor value exactly once. The suffix may contain arbitrary retries. -/
theorem first_permitted (ctx : EvalContext) (modulus : ctx.modulus = Field.modulus)
    (n : Fin 65536) (count : Nat) (rest : List _root_.Bool) :
    history ctx (ledger n Bool.false) (List.replicate count Bool.false ++ Bool.true :: rest) =
      (List.replicate count (.error "circuit constraint failed") ++ .ok (result n) :: rest.map denied,
       ledger n Bool.true) := by
  induction count with
  | zero =>
    simp [history, SDKConstructorInspectVerification.inspect_result ctx modulus,
      spent_history ctx modulus]
  | succ count ih =>
    simp only [List.replicate_succ, List.cons_append, history,
      SDKConstructorInspectVerification.inspect_result ctx modulus, Bool.false_eq_true,
      ↓reduceIte, ih]

theorem history_state (ctx : EvalContext) (modulus : ctx.modulus = Field.modulus)
    (n : Fin 65536) (requests : List _root_.Bool) :
    (history ctx (ledger n Bool.false) requests).2 =
      ledger n (requests.any id) := by
  induction requests with
  | nil => rfl
  | cons a rest ih =>
    rw [history, SDKConstructorInspectVerification.inspect_result ctx modulus]
    cases a <;> simp [ih, spent_history ctx modulus]

/-- A caller comparing the ordered replies, including exact error strings,
learns the amount iff some request was permitted. The state itself is not
part of this caller projection. -/
theorem history_release (ctx : EvalContext) (modulus : ctx.modulus = Field.modulus)
    (left right : Fin 65536) (requests : List _root_.Bool) :
    (history ctx (ledger left Bool.false) requests).1 =
      (history ctx (ledger right Bool.false) requests).1 ↔
        requests.any id = Bool.false ∨ left = right := by
  induction requests with
  | nil => simp [history]
  | cons a rest ih =>
    rw [history, history, SDKConstructorInspectVerification.inspect_result ctx modulus,
      SDKConstructorInspectVerification.inspect_result ctx modulus]
    cases a
    · simpa using ih
    · simp [spent_history ctx modulus, result, Fin.ext_iff]

include matched circuit

/-- After any source history, decoded inspection from its two resulting
cells succeeds exactly on the first allowed request. Each call starts with
a fresh transcript. -/
theorem next_inspection (ctx : EvalContext) (modulus : ctx.modulus = Field.modulus)
    (n : Fin 65536) (requests : List _root_.Bool) (spent : _root_.Bool)
    (frame : (history ctx (ledger n Bool.false) requests).2 = ledger n spent) :
    Accepted raw call hash allow n spent obs after ↔
      allow = Bool.true ∧ requests.any id = Bool.false ∧
        obs = observed n ∧ after = successor (embed n) := by
  rw [history_state ctx modulus] at frame
  have same : requests.any id = spent := by
    simpa [ledger] using frame
  rw [← same, accepted_iff raw call matched circuit]

set_option pp.fullNames true
set_option pp.funBinderTypes true

run_cmd do
  let mut rows := #[]
  for root in [``slots_initial, ``trace_iff, ``seed_bound, ``crossed_seed_rejected, ``source_and_spent,
      ``release_trace, ``inspection_two_run, ``spent_history, ``first_permitted,
      ``history_state, ``history_release, ``next_inspection] do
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

end Noctium.SDKInitializerInspection
