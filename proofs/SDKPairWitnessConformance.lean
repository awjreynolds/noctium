import proofs.SDKPairABI
import proofs.SDKPairWitnessControl
import proofs.SDKPairWitnessReconstruction

/-! One supplied callback reply. The circuit discloses a pair. The entrypoint
has no SDK return fields. Projection drops extra JSON properties. Provider
execution, persistence and settlement lie outside the model. -/
namespace Noctium.SDKPairWitnessConformance

open Lean Verification NativeRelation SDKPairWitnessVerification
open SDKPairABI (Route decode projectFrame canonicalFrame)
open SDKPairWitnessControl (interpret fields successful)
open SDKPairWitnessImpact (Accepted Matches successor)

def readback : NativeState.Machine → Option (Fin 256)
  | ⟨[.vector [.cell ⟨.field, n⟩]], _⟩ =>
    if bound : n.val < 256 then some ⟨n.val, bound⟩ else none
  | _ => none

private theorem successor_readback (n : Fin 256) :
    readback (successor (embed n)) = some n := by
  simp [readback, successor, NativeState.field, embed, n.isLt]

def claim (pub priv : Json) (route : Route) (args reply : Json) : Option (Unit × Fin 256) := do
  let r ← decode pub priv route args reply
  let disclosed ← (interpret r).disclosed
  return ((), disclosed.1)

private theorem claim_iff (pub priv : Json) (route : Route) (args reply : Json) (total : Fin 256) :
    claim pub priv route args reply = some ((), total) ↔
      ∃ r : Request, projectFrame pub priv route args reply = some (canonicalFrame r) ∧
        r.valid ∧ r.expected = total := by
  unfold claim
  simp only [← SDKPairABI.frame_iff]
  cases decode pub priv route args reply with
  | none => simp
  | some r =>
    by_cases valid : r.valid
    · simp [successful r valid, valid]
    · simp [SDKPairWitnessControl.refused r valid, valid]

private theorem native_valid (plan call : Json) (matched : Matches plan)
    (relation : SDKPairWitnessRelation.checked call = Bool.true) (hash : Hash)
    (r : Request) (old : Fin 256) (given proposed : Scalar) (after : NativeState.Machine)
    (native : Accepted plan call hash (embed r.expected) (embed old) given proposed
      r.privateFields after) : r.valid := by
  have bounds : given.val ≤ 255 ∧ proposed.val ≤ 255 := by
    obtain ⟨ops, _, _, ran, _⟩ := native
    exact SDKPairWitnessReconstruction.operand_bounds plan matched given proposed ops ran
  have raw := (SDKPairWitnessImpact.accepted_iff plan call matched relation hash _ _ _ _ _ _
    bounds.1 bounds.2).mp native
  rw [raw.2.2.1, raw.2.2.2.1] at native
  exact ((native_iff plan call matched relation hash r old r.expected r.expected after).mp native).1

theorem agreement (plan call : Json) (matched : Matches plan)
    (relation : SDKPairWitnessRelation.checked call = Bool.true)
    (hash : Hash) (ctx : EvalContext) (modulus : ctx.modulus = Field.modulus)
    (pub priv : Json) (route : Route) (args reply : Json) (old : Fin 256) :
    subject.entry.returns = [] ∧ subject.entry.callInputs = [] ∧
    (∀ total : Fin 256, claim pub priv route args reply = some ((), total) ↔
      ∃ (r : Request) (after : NativeState.Machine),
        projectFrame pub priv route args reply = some (canonicalFrame r) ∧
        interpret r = ⟨fields r.request, (total, Bool.true), some (total, Bool.true),
          [("cache/last", total)]⟩ ∧
        subject.entry.run ctx r.env (ledger old) = .ok (result total, ledger total) ∧
        Accepted plan call hash (embed r.expected) (embed old) (embed total) (embed total)
          r.privateFields after ∧ after = successor (embed total) ∧ readback after = some total) ∧
    (claim pub priv route args reply = none ↔
      ∀ r : Request, projectFrame pub priv route args reply = some (canonicalFrame r) →
        interpret r = ⟨fields r.request, fields r.answer, none, []⟩ ∧
        (∀ out next, subject.entry.run ctx r.env (ledger old) ≠ .ok (out, next)) ∧
        (∀ given proposed after, ¬ Accepted plan call hash (embed r.expected) (embed old)
          given proposed r.privateFields after)) := by
  refine ⟨rfl, rfl, ?_, ?_⟩
  · intro total
    rw [claim_iff]
    constructor
    · rintro ⟨r, frame, valid, rfl⟩
      exact ⟨r, _, frame, successful r valid,
        (accepted ctx modulus r old _ _).mpr ⟨valid, rfl, rfl⟩,
        (native_iff plan call matched relation hash r old _ _ _).mpr ⟨valid, rfl, rfl, rfl⟩,
        rfl, successor_readback r.expected⟩
    · rintro ⟨r, after, frame, _, _, native, _⟩
      obtain ⟨valid, same, _⟩ := (native_iff plan call matched relation hash r old _ _ _).mp native
      exact ⟨r, frame, valid, same.symm⟩
  · constructor
    · intro denied r frame
      have invalid : ¬ r.valid := by
        intro valid
        have success := (claim_iff pub priv route args reply r.expected).mpr ⟨r, frame, valid, rfl⟩
        simp [denied] at success
      exact ⟨SDKPairWitnessControl.refused r invalid,
        fun out next source => invalid ((accepted ctx modulus r old out next).mp source).1,
        fun g p after native => invalid (native_valid plan call matched relation hash r old g p after native)⟩
    · intro denied
      cases h : claim pub priv route args reply with
      | none => rfl
      | some pair =>
        obtain ⟨⟨⟩, total⟩ := pair
        obtain ⟨r, frame, valid, _⟩ := (claim_iff pub priv route args reply total).mp h
        exact ((denied r frame).2.1 _ _ ((accepted ctx modulus r old _ _).mpr ⟨valid, rfl, rfl⟩)).elim

set_option pp.fullNames true
set_option pp.funBinderTypes true

run_cmd do
  let mut rows := #[]
  for root in [``agreement] do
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

end Noctium.SDKPairWitnessConformance
