import proofs.SDKInitializerOperation
import proofs.SDKConstructorInspectOperation

/-! Join the two decoded relations on the actual machine, without assuming
that the initializer and the inspection were given the same amount. -/
namespace Noctium.SDKInitializerInspection

open Lean Verification NativeRelation SDKInitializerRelation
open NativeState (Machine field)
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
    simp [initial, field] at state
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

set_option pp.fullNames true
set_option pp.funBinderTypes true

run_cmd do
  let mut rows := #[]
  for root in [``slots_initial, ``trace_iff, ``seed_bound, ``crossed_seed_rejected, ``source_and_spent] do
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
