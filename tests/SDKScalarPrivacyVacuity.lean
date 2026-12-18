import proofs.SDKScalarVerification

namespace Noctium.SDKScalarVerification.Vacuity

open Verification

def releaseInputs (invocation : Invocation) : List Value := invocation.inputs.map Prod.snd

def weakenedPolicy : AuditPolicy :=
  { policy with privacy := { policy.privacy with releases := .declared releaseInputs } }

/-- The changed release premise supplies equality of the entire argument list
for admitted requests. The proof needs no fact about execution. -/
theorem privacy : PrivacyObligation weakenedPolicy := by
  intro left right admittedLeft admittedRight equivalent released _
  rcases left with ⟨ctx, argsLeft, before⟩
  rcases right with ⟨ctxRight, argsRight, beforeRight⟩
  have sameContext : ctx = ctxRight := equivalent.1
  have sameState : before = beforeRight := equivalent.2.1
  subst ctxRight beforeRight
  have preLeft : precondition ctx argsLeft before := admittedLeft.2
  have preRight : precondition ctx argsRight before := admittedRight.2
  obtain ⟨_, l, rfl⟩ := preLeft
  obtain ⟨_, r, rfl⟩ := preRight
  change l.env.map Prod.snd = r.env.map Prod.snd at released
  have sameInputs : l.env = r.env := by simpa [Request.env] using released
  change subject.entry.run ctx l.env before = subject.entry.run ctx r.env before
  rw [sameInputs]

def context : EvalContext := { modulus := Field.modulus, poseidon2 := fun _ _ _ => .error "unused" }
def first : Request := ⟨14, 3, 1, 1, 14, 1, 14⟩
def second : Request := ⟨14, 4, 1, 1, 14, 1, 14⟩
def invoke (request : Request) : Invocation := ⟨context, request.env, ledger 0⟩

/-- Both private seeds reach success for the same public request. Releasing
all inputs removes this pair from the comparison even though the source
observer and successful-only scope have not changed. -/
theorem successful_seed_pair_excluded :
    subject.admissible (invoke first) ∧ subject.admissible (invoke second) ∧
    subject.publicEquivalent (invoke first) (invoke second) ∧
    policy.privacy.releases.agrees (invoke first) (invoke second) ∧
    policy.privacy.scope.covers (subject.execute (invoke first)) (subject.execute (invoke second)) ∧
    ¬ weakenedPolicy.privacy.releases.agrees (invoke first) (invoke second) := by
  refine ⟨⟨⟨0, rfl⟩, rfl, first, rfl⟩, ⟨⟨0, rfl⟩, rfl, second, rfl⟩,
    ⟨rfl, rfl, rfl⟩, trivial, ?_, ?_⟩
  · have run (r : Request) (valid : r.valid) :
        subject.execute (invoke r) = .ok ([("result", .uint 255 r.expected.val)], ledger r.expected) :=
      (accepted context rfl r 0 _ _).mpr ⟨valid, rfl, rfl⟩
    exact ⟨⟨_, _, run first (by unfold Request.valid; decide)⟩,
      ⟨_, _, run second (by unfold Request.valid; decide)⟩⟩
  · change first.env.map Prod.snd ≠ second.env.map Prod.snd
    decide

#noctium_register_privacy privacy for weakenedPolicy
#print axioms privacy
#print axioms successful_seed_pair_excluded

end Noctium.SDKScalarVerification.Vacuity
