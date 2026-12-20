import proofs.SDKScalarHostInputs

/-! ScalarWitness.claim for a supplied sequence of five independent replies.
The SDK has no return fields. The circuit result feeds the total cell.
The model excludes provider execution, transport and settlement. -/
namespace Noctium.SDKScalarConformance

open Lean Verification NativeRelation SDKScalarVerification SDKScalarControl
open SDKScalarHostInputs (Conforms project)
open SDKScalarABI (decode values parseByte route)
open SDKScalarImpact (Accepted Matches successor)

theorem callback_frame (h : SDKScalarHostInputs.Invocation) (r : Request) :
    Conforms h r ↔
      ∃ f, project h = some f ∧ decode f = some r ∧
        f.replies.map Prod.fst = (providerTrace r.seed).map route ∧
        ((values f).mapM parseByte).map (fun ns =>
          (subject.entry.circuit.inputs.map Input.name).zip (ns.map fun n => Value.uint 255 n.val)) =
            some r.env ∧
        ((values f).mapM parseByte).map (List.map embed) =
          some (embed r.expected :: r.privateFields) := by
  constructor
  · intro host
    have decoded := SDKScalarABI.roundtrip r
    obtain ⟨env, tape, calls⟩ := SDKScalarABI.decoded_slots _ _ decoded
    exact ⟨_, (SDKScalarHostInputs.project_iff h r).mpr host, decoded, calls, env, tape⟩
  · rintro ⟨f, p, d, _⟩
    apply (SDKScalarHostInputs.decode_iff h r).mp
    rw [p]
    exact d

def readback : NativeState.Machine → Option (Fin 256)
  | ⟨[.vector [.cell ⟨.field, n⟩]], _⟩ =>
    if bound : n.val < 256 then some ⟨n.val, bound⟩ else none
  | _ => none

theorem successor_readback (n : Fin 256) :
    readback (successor (embed n)) = some n ∧
    (successor (embed n)).reads = [NativeState.field (embed n)] ∧
    subject.entry.circuit.outputs.map (fun o => (o.name, o.ty)) = [("result", .uint 255)] ∧
    subject.entry.callInputs = [] ∧ subject.entry.returns = [] := by
  refine ⟨?_, rfl, SDKScalarABI.source_layout.2⟩
  simp [readback, successor, NativeState.field, embed, n.isLt]

def claim (control : Json) (h : SDKScalarHostInputs.Invocation) : Option (Unit × Fin 256) := do
  let r ← project h >>= decode
  guard (successful control r)
  return ((), r.expected)

private theorem claim_iff (control : Json) (ok : checked control = Bool.true)
    (h : SDKScalarHostInputs.Invocation) (total : Fin 256) :
    claim control h = some ((), total) ↔
      ∃ r : Request, Conforms h r ∧ r.valid ∧ r.expected = total := by
  unfold claim
  simp only [← SDKScalarHostInputs.decode_iff, ← success_iff control ok]
  cases d : project h >>= decode with
  | none => simp
  | some r => cases s : successful control r <;> simp [s, guard, failure, Pure.pure]

theorem agreement (control plan call : Json) (ok : checked control = Bool.true)
    (matched : Matches plan) (relation : SDKScalarRelation.checked call = Bool.true)
    (hash : Hash) (ctx : EvalContext) (modulus : ctx.modulus = Field.modulus)
    (h : SDKScalarHostInputs.Invocation) (old total : Fin 256) :
    claim control h = some ((), total) ↔
      ∃ (r : Request) (after : NativeState.Machine), Conforms h r ∧
        run control r = some (.completed (providerTrace r.seed) [("cache/last", total)] total) ∧
        subject.entry.run ctx r.env (ledger old) =
          .ok ([("result", .uint 255 total.val)], ledger total) ∧
        Accepted plan call hash (embed r.expected) (embed old) (embed total) (embed total)
          r.privateFields after ∧ after = successor (embed total) ∧ readback after = some total := by
  rw [claim_iff control ok]
  constructor
  · rintro ⟨r, host, valid, rfl⟩
    have done := successful_observation control ok r valid
    rw [successful_journal_is_latest_stage r valid] at done
    exact ⟨r, _, host, done, (accepted ctx modulus r old _ _).mpr ⟨valid, rfl, rfl⟩,
      (native_iff plan call matched relation hash r old _ _ _).mpr ⟨valid, rfl, rfl, rfl⟩,
      rfl, (successor_readback r.expected).1⟩
  · rintro ⟨r, after, host, _, _, native, _⟩
    obtain ⟨valid, same, _⟩ := (native_iff plan call matched relation hash r old _ _ _).mp native
    exact ⟨r, host, valid, same.symm⟩

/-- Malformed invocations have no conforming request. For a decoded request,
refusal rules out every source success and every candidate native transition. -/
theorem refused (control plan call : Json) (ok : checked control = Bool.true)
    (matched : Matches plan) (relation : SDKScalarRelation.checked call = Bool.true)
    (hash : Hash) (ctx : EvalContext) (modulus : ctx.modulus = Field.modulus)
    (h : SDKScalarHostInputs.Invocation) (old : Fin 256) :
    claim control h = none ↔
      ∀ r : Request, Conforms h r →
        (∀ out next, subject.entry.run ctx r.env (ledger old) ≠ .ok (out, next)) ∧
        (∀ given proposed after, ¬ Accepted plan call hash (embed r.expected) (embed old)
          given proposed r.privateFields after) := by
  constructor
  · intro denied r host
    have invalid : ¬ r.valid := by
      intro valid
      have success := (claim_iff control ok h r.expected).mpr ⟨r, host, valid, rfl⟩
      simp [denied] at success
    constructor
    · exact fun out next source => invalid ((accepted ctx modulus r old out next).mp source).1
    · intro given proposed after native
      have raw := (SDKScalarReconstruction.accepted_raw_iff plan call matched relation hash
        _ _ _ _ _ _).mp native
      rw [raw.2.2.1, raw.2.2.2.1] at native
      exact invalid ((native_iff plan call matched relation hash r old r.expected r.expected after).mp
        native).1
  · intro denied
    cases result : claim control h with
    | none => rfl
    | some pair =>
      obtain ⟨⟨⟩, total⟩ := pair
      obtain ⟨r, _, host, _, source, _⟩ :=
        (agreement control plan call ok matched relation hash ctx modulus h old total).mp result
      exact ((denied r host).1 _ _ source).elim

set_option pp.fullNames true
set_option pp.funBinderTypes true

run_cmd do
  let mut rows := #[]
  for root in [``callback_frame, ``successor_readback, ``agreement, ``refused] do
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

end Noctium.SDKScalarConformance
