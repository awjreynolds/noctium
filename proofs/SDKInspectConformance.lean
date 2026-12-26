import proofs.SDKInspectABI
import proofs.SDKConstructorConformance

/-! Parsed ConstructorPreflight.inspect records and the checked native transition.
The stack carries persistent cells. The read log belongs to the current call.
No claim about ledger provenance, JSON parsing, host execution or settlement. -/
namespace Noctium.SDKInspectConformance

open Lean Verification NativeRelation SDKConstructorInspectImpact
open SDKConstructorInspectVerification
open SDKInspectABI (decodePublic decodePrivate decodeState decodeResult encodeState encodeResult inspect)

/-- Reuse the initializer's cell decoder on the persistent portion of the machine. -/
def stateRecord (after : NativeState.Machine) :=
  SDKConstructorConformance.readback { after with reads := [] }

def resultRecord : List Scalar → Option Json
  | [x] => if h : x.val < 65536 then some (encodeResult ⟨x.val, h⟩) else none
  | _ => none

theorem successor_readback (amount : Fin 65536) :
    stateRecord (successor (embed amount)) = some (encodeState amount Bool.true) ∧
    resultRecord (observed amount).returns = some (encodeResult amount) := by
  simp [stateRecord, successor, SDKConstructorConformance.readback, stored, NativeState.sized,
    NativeState.boolean, bit, one, observed, resultRecord, embed, amount.isLt]

/-- No caller witness or hidden input. The native relation still quantifies
a circuit assignment and checks the public read operands. -/
theorem no_private_witnesses (raw call : Json) (matched : Matches raw)
    (checked : SDKConstructorInspectRelation.checked call = Bool.true)
    (hash : Hash) (allow : _root_.Bool) (amount : Fin 65536) (spent : _root_.Bool)
    (obs : Observation) (after : NativeState.Machine)
    (sat : Accepted raw call hash allow amount spent obs after) :
    subject.entry.circuit.privateOrigins = [] ∧ subject.entry.callInputs = [] ∧
    subject.entry.circuit.inputs.map (fun i => (i.name, i.ty, i.visibility)) =
      [("allowCall", .bool, .«public»)] ∧ obs.hidden = [] := by
  obtain ⟨_, _, rfl, _⟩ := (accepted_iff raw call matched checked _ _ _ _ _ _).mp sat
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem native_readback (raw call : Json) (matched : Matches raw)
    (checked : SDKConstructorInspectRelation.checked call = Bool.true)
    (hash : Hash) (allow : _root_.Bool) (amount : Fin 65536) (spent : _root_.Bool)
    (obs : Observation) (after : NativeState.Machine)
    (sat : Accepted raw call hash allow amount spent obs after) :
    obs.returns = [embed amount] ∧ after = successor (embed amount) ∧
    after.reads = [NativeState.field one, stored (embed amount),
      NativeState.boolean Bool.false] ∧
    stateRecord after = some (encodeState amount Bool.true) ∧
    resultRecord obs.returns = some (encodeResult amount) ∧
    (stateRecord after >>= decodeState) = some (amount, Bool.true) ∧
    (resultRecord obs.returns >>= decodeResult) = some amount := by
  obtain ⟨_, _, rfl, _, rfl⟩ := (native_iff raw call matched checked _ _ _ _ _ _).mp sat
  obtain ⟨state, reply⟩ := successor_readback amount
  rw [state, reply]
  exact ⟨rfl, rfl, rfl, rfl, rfl, (SDKInspectABI.encode_roundtrip allow amount Bool.true).2.2⟩

private theorem inspect_iff (pub priv state reply next : Json) :
    inspect pub priv state = some (reply, next) ↔
      ∃ amount : Fin 65536, decodePublic pub = some Bool.true ∧ decodePrivate priv = some () ∧
        decodeState state = some (amount, Bool.false) ∧
        reply = encodeResult amount ∧ next = encodeState amount Bool.true := by
  cases p : decodePublic pub with
  | none => simp [inspect, p]
  | some allow =>
    cases q : decodePrivate priv with
    | none => simp [inspect, p, q]
    | some u =>
      cases s : decodeState state with
      | none => simp [inspect, p, q, s]
      | some pair =>
        obtain ⟨amount, spent⟩ := pair
        cases allow <;> cases spent <;> simp [inspect, p, q, s]
        exact and_congr eq_comm eq_comm

theorem agreement (raw call : Json) (matched : Matches raw)
    (checked : SDKConstructorInspectRelation.checked call = Bool.true)
    (hash : Hash) (ctx : EvalContext) (modulus : ctx.modulus = Field.modulus)
    (pub priv state reply next : Json) :
    inspect pub priv state = some (reply, next) ↔
      ∃ allow amount spent obs after,
        decodePublic pub = some allow ∧ decodePrivate priv = some () ∧
        decodeState state = some (amount, spent) ∧
        Accepted raw call hash allow amount spent obs after ∧
        subject.entry.run ctx (inputs allow) (ledger amount spent) =
          .ok (result amount, ledger amount Bool.true) ∧
        ReturnMatches (result amount) obs.returns ∧ obs.hidden = [] ∧
        resultRecord obs.returns = some reply ∧ stateRecord after = some next ∧
        decodeResult reply = some amount ∧ decodeState next = some (amount, Bool.true) := by
  rw [inspect_iff]
  constructor
  · rintro ⟨amount, p, q, s, rfl, rfl⟩
    have sat := (accepted_iff raw call matched checked hash Bool.true amount Bool.false
      (observed amount) (successor (embed amount))).mpr ⟨rfl, rfl, rfl, rfl⟩
    obtain ⟨next, reply⟩ := successor_readback amount
    have round := (SDKInspectABI.encode_roundtrip Bool.true amount Bool.true).2.2
    exact ⟨_, _, _, _, _, p, q, s, sat, (soundness raw call matched checked hash ctx modulus
      _ _ _ _ _ sat).1, rfl, rfl, reply, next, round.2, round.1⟩
  · rintro ⟨allow, amount, spent, obs, after, p, q, s, sat, _, _, _, replyEq, nextEq, _⟩
    obtain ⟨rfl, rfl, rfl, rfl⟩ := (accepted_iff raw call matched checked _ _ _ _ _ _).mp sat
    obtain ⟨nextRecord, replyRecord⟩ := successor_readback amount
    exact ⟨amount, p, q, s, Option.some.inj (replyEq.symm.trans replyRecord),
      Option.some.inj (nextEq.symm.trans nextRecord)⟩

theorem refused (raw call : Json) (matched : Matches raw)
    (checked : SDKConstructorInspectRelation.checked call = Bool.true)
    (hash : Hash) (ctx : EvalContext) (modulus : ctx.modulus = Field.modulus)
    (pub priv state : Json) :
    inspect pub priv state = none ↔
      ∀ allow amount spent, decodePublic pub = some allow → decodePrivate priv = some () →
        decodeState state = some (amount, spent) →
        (∀ out next, subject.entry.run ctx (inputs allow) (ledger amount spent) ≠ .ok (out, next)) ∧
        (∀ obs after, ¬ Accepted raw call hash allow amount spent obs after) := by
  constructor
  · intro denied allow amount spent p q s
    have guard : allow = Bool.false ∨ spent = Bool.true := by
      cases allow <;> cases spent <;> simp [inspect, p, q, s] at denied ⊢
    exact (SDKInspectABI.refused raw call matched checked hash ctx modulus pub priv state
      allow amount spent p q s guard).2
  · intro denied
    cases h : inspect pub priv state with
    | none => rfl
    | some pair =>
      obtain ⟨reply, next⟩ := pair
      obtain ⟨_, _, _, obs, after, p, q, s, sat, _⟩ :=
        (agreement raw call matched checked hash ctx modulus pub priv state reply next).mp h
      exact ((denied _ _ _ p q s).2 obs after sat).elim

set_option pp.fullNames true
set_option pp.funBinderTypes true

run_cmd do
  let mut rows := #[]
  for root in [``successor_readback, ``no_private_witnesses, ``native_readback, ``agreement,
      ``refused] do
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

end Noctium.SDKInspectConformance
