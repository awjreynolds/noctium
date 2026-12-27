import proofs.SDKPairABI

/-! PairCallArguments.claim at the projected SDK boundary. The caller compares
the supplied header with the request. Neither provider execution nor a
commitment opening follows from the native relation. -/
namespace Noctium.SDKPairArgumentsConformance

open Lean Verification NativeRelation SDKPairArgumentsVerification
open SDKPairABI (decode projectFrame canonicalFrame frame_iff rawInputs)
open SDKPairArgumentsImpact (Accepted Matches successor)
open SDKPairArgumentsReconstruction (RawAccepted accepted_raw_iff)

structure Invocation where
  publicInput : Json
  privateInput : Json
  route : SDKPairABI.Route
  providerArgs : Json
  providerReply : Json

def Conforms (h : Invocation) (r : Request) : Prop :=
  projectFrame h.publicInput h.privateInput h.route h.providerArgs h.providerReply =
    some (canonicalFrame r)

def claim (h : Invocation) (header : List Scalar) : Option (Fin 256) := do
  let r ← decode h.publicInput h.privateInput h.route h.providerArgs h.providerReply
  if header = committedFields r ∧ r.answer.amount = r.expected ∧ r.answer.okay = Bool.true
    then some r.expected else none

private theorem claim_iff (h : Invocation) (header : List Scalar) (amount : Fin 256) :
    claim h header = some amount ↔
      ∃ r, Conforms h r ∧ HeaderMatches r header ∧ r.valid ∧ r.expected = amount := by
  simp only [claim, Conforms, ← frame_iff, header_iff, SDKPairWitnessVerification.Request.valid]
  cases decode h.publicInput h.privateInput h.route h.providerArgs h.providerReply with
  | none => simp
  | some r =>
    simp only [Bind.bind, Option.bind, Option.some.injEq]
    split <;> simp_all [and_assoc]

variable {plan call : Json} (matched : Matches plan)
    (relation : SDKPairArgumentsRelation.checked call = Bool.true)
    (hash : Hash) (ctx : EvalContext) (modulus : ctx.modulus = Field.modulus)

include matched relation modulus in
theorem agreement (h : Invocation) (header : List Scalar) (old amount : Fin 256) :
    claim h header = some amount ↔
      ∃ (r : Request) (after : NativeState.Machine), Conforms h r ∧ HeaderMatches r header ∧
        SDKPairArgumentsFrame.project (rawInputs r) header = some r.env ∧
        subject.entry.run ctx r.env (ledger old) = .ok (result amount, ledger amount) ∧
        (result amount).lookup "amount" = some (.uint 255 amount.val) ∧
        ReturnMatches (result amount) [embed amount] ∧
        Accepted plan call hash (embed r.expected) (embed old) (embed amount) (embed amount)
          header (privateFields r) [embed amount] after ∧ after = successor (embed amount) := by
  rw [claim_iff]
  constructor
  · rintro ⟨r, host, aligned, valid, rfl⟩
    have native := (native_iff plan call matched relation hash r old _ _ header _ _).mpr
      ⟨(header_iff _ _).mp aligned, valid, rfl, rfl, rfl, rfl⟩
    exact ⟨r, _, host, aligned, SDKPairArgumentsFrame.project_encoded r _ _ ⟨rfl, aligned, rfl⟩,
      (accepted ctx modulus r old _ _).mpr ⟨valid, rfl, rfl⟩, rfl, (return_iff _ _).mpr rfl,
      native.2, rfl⟩
  · rintro ⟨r, after, host, aligned, _, _, _, _, native, _⟩
    obtain ⟨_, valid, _, same, _⟩ :=
      (native_iff plan call matched relation hash r old _ _ _ _ _).mp ⟨aligned, native⟩
    have same := congrArg (fun y : Scalar => y.val) same.symm
    exact ⟨r, host, aligned, valid, Fin.ext same⟩

/- Malformed frames admit no conforming request. For an aligned frame,
a rejected reply rules out every source result and every raw native write. -/
include matched relation modulus in
theorem refused (h : Invocation) (header : List Scalar) (old : Fin 256) :
    claim h header = none ↔
      ∀ r, Conforms h r → HeaderMatches r header →
        (∀ out next, subject.entry.run ctx r.env (ledger old) ≠ .ok (out, next)) ∧
        (∀ given proposed returns after, ¬ RawAccepted plan call hash (embed old)
          given proposed (rawInputs r) header returns after) := by
  constructor
  · intro denied r host aligned
    have invalid : ¬ r.valid := by
      intro valid
      have done := (claim_iff h header r.expected).mpr ⟨r, host, aligned, valid, rfl⟩
      simp [denied] at done
    constructor
    · exact fun out next source => invalid ((accepted ctx modulus r old out next).mp source).1
    · intro given proposed returns after native
      obtain ⟨pub, _, _, reply, _⟩ := (accepted_raw_iff matched relation).mp native
      change [embed r.expected] = [given] at pub
      change privateFields r = [given, one] at reply
      rw [← (List.cons.inj pub).1] at reply
      have flag : bit r.answer.okay = one ↔ r.answer.okay = Bool.true := by
        cases r.answer.okay <;> simp [bit, zero_ne_one]
      simp only [privateFields, List.cons.injEq, and_true, flag] at reply
      exact invalid ⟨by simpa [embed, Fin.ext_iff] using reply.1, reply.2⟩
  · intro denied
    cases done : claim h header with
    | none => rfl
    | some amount =>
      obtain ⟨r, _, host, aligned, _, source, _⟩ :=
        (agreement matched relation hash ctx modulus h header old amount).mp done
      exact ((denied r host aligned).1 _ _ source).elim

theorem tampered_header (h : Invocation) (r : Request) (host : Conforms h r)
    (header : List Scalar) (changed : header ≠ committedFields r) :
    claim h header = none := by
  unfold claim
  rw [(frame_iff _ _ _ _ _ _).mpr host]
  simp [changed]

set_option pp.fullNames true
set_option pp.funBinderTypes true

run_cmd do
  let mut rows := #[]
  for root in [``agreement, ``refused, ``tampered_header] do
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

end Noctium.SDKPairArgumentsConformance
