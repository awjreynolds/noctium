import proofs.SDKScalarAssertionRecording
import proofs.SDKScalarHostInputs
import proofs.SDKScalarRegistration

/-! Project production callback events to the generated scalar ABI. The
projection preserves provider routing and wire values. Invocation identity
and execution paths do not appear in the SDK frame. A rejected cache read
never enters the tape. A failed lookup assertion leaves a complete frame,
so decoding alone does not authorize a successful result. -/
namespace Noctium.SDKScalarTape

open Witness.Semantics SDKScalarRecording SDKScalarRefusal SDKScalarABI
open SDKScalarVerification (Request)

def callback (e : WitnessInvocation) : Option (Route × String) := do
  let .value (.scalar (.uint 255 n)) := e.reply | none
  let args ← match e.arguments with
    | [] => some []
    | [.scalar (.uint 255 key)] => some [("seed", toString key)]
    | _ => none
  return (⟨e.site, e.name, e.operation, e.capability, e.privateKey, args⟩, toString n)

def frame (x seed : Fin 256) (events : List WitnessInvocation) : Option Frame := do
  return ⟨[("expected", decimal x)], [("seed", decimal seed)], ← events.mapM callback⟩

theorem tape_frame (x seed lookup : Fin 256) :
    frame x seed (tape lookup seed) = some (encode (answers x seed 1 lookup)) := by
  rfl

def observed (p : Provider) (x seed : Fin 256) : Option Frame := do
  let inv ← (record p x seed).toOption
  frame x seed inv.observation.tape

theorem observed_frame (readyOK : ready = Bool.true) (control : Lean.Json)
    (ok : SDKScalarControl.checked control = Bool.true)
    (p : Provider) (x seed cache lookup : Fin 256)
    (cached : p cacheRequest = .value (value cache))
    (found : p (lookupRequest seed) = .value (value lookup)) :
    observed p x seed = some (if cache = 1 then encode (answers x seed 1 lookup)
      else ⟨[("expected", decimal x)], [("seed", decimal seed)], []⟩) := by
  unfold observed
  by_cases overlay : cache = 1
  · subst cache
    rw [ite_eq_left rfl]
    by_cases matched : lookup = x
    · subst lookup
      rw [show record p x seed = .ok (recordFor x seed) from recorded readyOK p x seed cached found]
      exact tape_frame x seed x
    · rw [(lookup_refusal readyOK control ok p x seed lookup cached found matched).1]
      exact tape_frame x seed lookup
  · rw [ite_eq_right overlay, (cache_refusal readyOK control ok p x seed cache lookup overlay cached).1]
    rfl

theorem decoded_iff (readyOK : ready = Bool.true) (control : Lean.Json)
    (ok : SDKScalarControl.checked control = Bool.true)
    (p : Provider) (x seed cache lookup : Fin 256)
    (cached : p cacheRequest = .value (value cache))
    (found : p (lookupRequest seed) = .value (value lookup)) (r : Request) :
    (observed p x seed >>= decode) = some r ↔ cache = 1 ∧ r = answers x seed 1 lookup := by
  rw [observed_frame readyOK control ok p x seed cache lookup cached found]
  by_cases overlay : cache = 1
  · simp only [ite_eq_left overlay, Bind.bind, Option.bind,
        (SDKScalarABI.decode_iff _ (answers x seed 1 lookup)).mpr rfl]
    simp [overlay, eq_comm]
  · simp only [ite_eq_right overlay, Bind.bind, Option.bind, SDKScalarABI.decode_iff]
    simp [overlay, encode, SDKScalarControl.providerTrace]

/-- The actual recorded replies and the projected host callback fields
agree on a complete request exactly when both projections describe the
same frame. The two lookups share a pure provider response. -/
theorem host_iff (readyOK : ready = Bool.true) (control : Lean.Json)
    (ok : SDKScalarControl.checked control = Bool.true)
    (p : Provider) (x seed cache lookup : Fin 256)
    (cached : p cacheRequest = .value (value cache))
    (found : p (lookupRequest seed) = .value (value lookup))
    (h : SDKScalarHostInputs.Invocation) :
    (∃ r, (observed p x seed >>= decode) = some r ∧
      (SDKScalarHostInputs.project h >>= decode) = some r) ↔
      cache = 1 ∧ SDKScalarHostInputs.Conforms h (answers x seed 1 lookup) := by
  simp only [decoded_iff readyOK control ok p x seed cache lookup cached found,
    SDKScalarHostInputs.decode_iff]
  exact ⟨fun ⟨_, ⟨c, eq⟩, conforms⟩ => ⟨c, eq ▸ conforms⟩,
    fun ⟨c, conforms⟩ => ⟨_, ⟨c, rfl⟩, conforms⟩⟩

/-- Select the control from the registered compiler result. Even when
the tape decodes, both lookup assertions still have to succeed. -/
theorem registered (gate : SDKScalarRegistration.checked = Bool.true)
    (gates : SDKScalarReplay.checked = Bool.true) :
    ∃ c linked, Witness.compile TypedWitness.scalarProgram "scalar" "TypedWitness.scalarRelation" "" = .ok c ∧
      SDKScalarRegistration.bindClaim c = .ok linked ∧ SDKScalarControl.checked linked.plan = Bool.true ∧
      ∀ (p : Provider) (x seed cache lookup : Fin 256),
        p cacheRequest = .value (value cache) →
        p (lookupRequest seed) = .value (value lookup) →
        ∀ r, ((observed p x seed >>= decode) = some r ∧
          SDKScalarControl.successful linked.plan r = Bool.true) ↔
          cache = 1 ∧ lookup = x ∧ r = answers x seed 1 x := by
  have readyOK : ready = Bool.true := by
    simp only [SDKScalarReplay.checked, Bool.and_eq_true] at gates
    exact gates.1.1
  obtain ⟨prog, _, _, c, _, linked, compiled, _, bound, ok, _⟩ :=
    SDKScalarRegistration.preservation.mp gate
  rw [prog] at compiled
  refine ⟨c, linked, compiled, bound, ok, ?_⟩
  intro p x seed cache lookup cached found r
  rw [decoded_iff readyOK _ ok p x seed cache lookup cached found, SDKScalarControl.success_iff _ ok]
  constructor
  · rintro ⟨⟨overlay, rfl⟩, valid⟩
    have same : lookup = x := valid.2.2.2.1
    exact ⟨overlay, same, by rw [same]⟩
  · rintro ⟨overlay, rfl, rfl⟩
    exact ⟨⟨overlay, rfl⟩, rfl, rfl, rfl, rfl, rfl⟩

end Noctium.SDKScalarTape
