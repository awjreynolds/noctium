import proofs.SDKPairNativeJoin
import proofs.SDKPairArgumentsFrame

/-! Project the source callee environment from a checked decoded pair. The
ordered caller fields fix the callee inputs independently of the two hash
oracles. The theorem covers the independent source callee run. Offer
authentication, foreign dispatch and settlement are outside this scope. -/
namespace Noctium.SDKPairLinkedFrame

open Lean Verification NativeRelation SDKPairNativeJoin
open SDKPairComposition (Forward)
open SDKPairCallerVerification (privateFields)
open SDKPairCallerReconstruction (decodeInputs)
open SDKPairArgumentsFrame (project project_encoded)
open SDKPairArgumentsVerification (subject ledger result ReturnMatches
  header_iff return_iff accepted selectedArguments arguments argument_values)

private theorem project_emit (route : List Nat) (f : Forward) (digest : Scalar) :
    project (emit route f digest).calleeTape (emit route f digest).header = some (request f).env :=
  project_encoded (request f) _ _ ⟨rfl, (header_iff _ _).mpr rfl, rfl⟩

/-- The caller decoder and the callee projection identify one source
environment. Its ordered arguments and actual return agree with the frame. -/
theorem decoded_source {callerHash offerHash : Hash} {t : Frame}
    (checked : check callerHash offerHash t = Bool.true) :
    ∃ f, decodeInputs t.callerTape = some (t.target, f) ∧
      project t.calleeTape t.header = some (request f).env ∧
      selectedArguments (request f).env = some (arguments (request f)) ∧
      ReturnMatches (result f.expected) t.returns ∧
      ∀ ctx : EvalContext, ctx.modulus = Field.modulus → ∀ old : Fin 256,
        subject.entry.run ctx (request f).env (ledger old) =
          .ok (result f.expected, ledger f.expected) := by
  obtain ⟨f, address, shape, _, _⟩ := reconstruct checked
  refine ⟨f, ?_, ?_, argument_values _, ?_, fun ctx modulus old => ?_⟩
  · rw [shape]
    exact SDKPairCallerReconstruction.decode_encode _ address _
  · rw [shape]
    exact project_emit _ _ _
  · apply (return_iff _ _).mpr
    rw [shape]
    rfl
  · exact (accepted ctx modulus (request f) old _ _).mpr ⟨⟨rfl, rfl⟩, rfl, rfl⟩

private theorem env_iff_tail (f g : Forward) :
    (request f).env = (request g).env ↔ (privateFields f).tail = (privateFields g).tail := by
  rcases f with ⟨_, ⟨a, flag⟩, x⟩
  rcases g with ⟨_, ⟨b, otherFlag⟩, y⟩
  cases flag <;> cases otherFlag <;>
    simp [request, SDKPairWitnessVerification.Request.env, privateFields,
      SDKPairCallerVerification.embed, bit, zero, one, Fin.ext_iff, and_comm]

/-- Comparing projected environments retains exactly the three caller
fields after the opening, including the request bit and expected return. -/
theorem projected_iff {callerHash offerHash otherHash otherOffer : Hash} {t u : Frame}
    (left : check callerHash offerHash t = Bool.true)
    (right : check otherHash otherOffer u = Bool.true) :
    project t.calleeTape t.header = project u.calleeTape u.header ↔
      t.callerTape.privateValues.tail = u.callerTape.privateValues.tail := by
  obtain ⟨f, _, first, _, _⟩ := reconstruct left
  obtain ⟨g, _, second, _, _⟩ := reconstruct right
  rw [first, second, project_emit, project_emit, Option.some.injEq]
  exact env_iff_tail f g

private theorem preimage_eq {callerHash offerHash : Hash} {t : Frame}
    (checked : check callerHash offerHash t = Bool.true) : t.callerTape.privateValues = t.preimage := by
  obtain ⟨_, _, shape, _, _⟩ := reconstruct checked
  rw [shape]
  rfl

/-- A different header cannot satisfy the same ordered caller tape even
when both hash oracles are replaced. -/
theorem replaced_header_rejected {callerHash offerHash : Hash} {t : Frame}
    (checked : check callerHash offerHash t = Bool.true) (header : List Scalar)
    (different : header ≠ t.header) (otherHash otherOffer : Hash) :
    check otherHash otherOffer {t with header := header} = Bool.false := by
  cases crossed : check otherHash otherOffer {t with header := header} with
  | «false» => rfl
  | «true» =>
    have original := preimage_eq checked
    have modified := preimage_eq crossed
    have same : t.opening :: (header ++ t.returns) = t.opening :: (t.header ++ t.returns) :=
      modified.symm.trans original
    exact (different (List.append_cancel_right (List.cons.inj same).2)).elim

set_option pp.fullNames true
set_option pp.funBinderTypes true

run_cmd do
  let mut rows := #[]
  for root in [``decoded_source, ``projected_iff, ``replaced_header_rejected] do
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

end Noctium.SDKPairLinkedFrame
