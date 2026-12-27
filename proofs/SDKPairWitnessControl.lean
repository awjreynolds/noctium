import proofs.SDKPairWitnessVerification

/-! PairWitness.claim with one authorized provider, a canonical typed reply,
an empty invocation journal and permission to stage cache/last. The provider
sees the private request and supplies the reply. The caller sees whether the
invocation succeeded. Transport, resource limits, persistence and native
execution lie outside this model. -/
namespace Noctium.SDKPairWitnessControl

open Lean SDKPairWitnessVerification

/-- Compare the complete control and binding with the actual Lean compiler.
The supplied call relation is opaque here. Its semantics need separate evidence. -/
def checked (control : Json) (binding : String) (call : Json) : _root_.Bool :=
  match Witness.compile TypedWitness.pairProgram "pair" "TypedWitness.pairRelation" with
  | .error _ => Bool.false
  | .ok compiled =>
    match Witness.bindEntrypoint compiled call "TypedWitness.PairWitness" "claim"
        "TypedWitness.PairWitness.claim.zkir" "midnight-ledger-10-zkir-4.0.0-rc.2" with
    | .error _ => Bool.false
    | .ok bound => control == bound.plan && binding == (bound.binding.compress ++ "\n")

abbrev Fields := Fin 256 × _root_.Bool
abbrev Journal := List (String × Fin 256)

def fields (p : Pair) : Fields := (p.amount, p.okay)

structure Observation where
  request : Fields
  reply : Fields
  disclosed : Option Fields
  writes : Journal
  deriving DecidableEq, Repr

def Observation.providerView (obs : Observation) : Fields × Fields :=
  (obs.request, obs.reply)

/-- The callback precedes both assertions. Neither refusal reveals which
assertion failed in the caller's completion status. -/
def interpret (r : Request) : Observation :=
  let seen : Observation := ⟨fields r.request, fields r.answer, none, []⟩
  if r.answer.amount = r.expected then
    if r.answer.okay = Bool.true then
      {seen with writes := [("cache/last", r.answer.amount)], disclosed := some (fields r.answer)}
    else seen
  else seen

theorem callback_fields (r : Request) :
    (interpret r).request = fields r.request ∧ (interpret r).reply = fields r.answer := by
  by_cases amount : r.answer.amount = r.expected <;>
    by_cases flag : r.answer.okay = Bool.true <;> simp [interpret, amount, flag]

theorem successful (r : Request) (valid : r.valid) :
    interpret r = ⟨fields r.request, (r.expected, Bool.true), some (r.expected, Bool.true),
      [("cache/last", r.expected)]⟩ := by
  simp [interpret, fields, valid.1, valid.2]

theorem refused (r : Request) (invalid : ¬ r.valid) :
    interpret r = ⟨fields r.request, fields r.answer, none, []⟩ := by
  by_cases amount : r.answer.amount = r.expected
  · have flag : r.answer.okay ≠ Bool.true := fun h => invalid ⟨amount, h⟩
    simp [interpret, amount, flag]
  · simp [interpret, amount]

theorem status_iff (r : Request) :
    (interpret r).disclosed.isSome = Bool.true ↔ r.valid := by
  by_cases valid : r.valid
  · rw [successful r valid]
    exact iff_of_true rfl valid
  · rw [refused r valid]
    exact iff_of_false (by simp) valid

/-- The model completes exactly on successful executions of the elaborated
source entrypoint with its specified output and ledger successor. -/
theorem source_iff (ctx : EvalContext) (modulus : ctx.modulus = Field.modulus)
    (r : Request) (old : Fin 256) :
    (interpret r).disclosed.isSome = Bool.true ↔
      subject.entry.run ctx r.env (ledger old) = .ok (result r.expected, ledger r.expected) := by
  rw [status_iff, accepted ctx modulus r old]
  simp

/-- Successful calls with equal public inputs have the same disclosed result
and staged write. Comparing provider traffic still distinguishes the request. -/
theorem provider_iff (a b : Request) (same : a.expected = b.expected)
    (left : a.valid) (right : b.valid) :
    (interpret a).disclosed = (interpret b).disclosed ∧
    (interpret a).writes = (interpret b).writes ∧
    ((interpret a).providerView = (interpret b).providerView ↔
      a.request.amount = b.request.amount ∧ a.request.okay = b.request.okay) := by
  simp [successful a left, successful b right, same, fields, Observation.providerView]

/-- At fixed public input a caller observing success learns reply validity.
Changing only the private reply flag suffices to change this observation. -/
theorem flag_visible (expected : Fin 256) (request : Pair) :
    let yes := interpret ⟨expected, request, ⟨expected, Bool.true⟩⟩
    let no := interpret ⟨expected, request, ⟨expected, Bool.false⟩⟩
    yes.request = no.request ∧ yes.disclosed.isSome ≠ no.disclosed.isSome ∧ no.writes = [] := by
  simp [interpret]

end Noctium.SDKPairWitnessControl
