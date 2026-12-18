import proofs.EligibilityEscrowArtifact

namespace Noctium.EligibilityEscrowArtifactPrivacy

open Verification NativeRelation NativeState EligibilityEscrowArtifact

/-- Equality of these fields fixes the public arguments and the entering
ledger. The same source and native hash oracles are shared separately. -/
structure PublicRequest where
  beneficiary : Scalar
  tag : Scalar
  registered : Scalar
  locked : Scalar
  prior : Scalar
  oldPayee : Scalar

/-- A successful artifact execution has a satisfying decoded circuit witness
and the matching authenticated ledger run. The supplied read lanes need not
be the genuine entering cells until the replay proves it. -/
structure Execution (planBytes callBytes : ArtifactBytes.Bytes) (hash : Hash)
    (request : PublicRequest) (credential : Scalar) where
  decoded : Program
  assignment : Assignment
  registeredRead : Scalar
  lockedRead : Scalar
  priorRead : Scalar
  groups : List (List Scalar)
  after : Machine
  circuitDecoded : decodeCircuit callBytes = .ok decoded
  satisfies : CircuitSatisfies hash decoded
    (streams request.beneficiary request.tag credential registeredRead lockedRead priorRead) assignment groups
  executed : ImpactPlanAgreement.runPlanBytes 2 Impact.context
    (Impact.environment request.beneficiary request.tag registeredRead lockedRead priorRead)
    planBytes (entering request.registered request.locked request.prior request.oldPayee) = some after

/-- The decoded observer sees the public circuit input lanes, active Impact
groups and activity, circuit output, and final modeled ledger. This
observation excludes proof bytes, binding and communications commitments,
and host-side errors, timing, and transport. -/
structure Observation where
  publicInputs : List Scalar
  groups : List (List Scalar)
  activity : List (Option Nat)
  returns : List Scalar
  after : Machine

def observe {planBytes callBytes hash request credential}
    (execution : Execution planBytes callBytes hash request credential) : Observation :=
  ⟨execution.decoded.inputValues .public execution.assignment,
    execution.groups, execution.decoded.skips execution.assignment,
    execution.decoded.returns execution.assignment, execution.after⟩

/-- This projection belongs to the private witness, outside the observer. -/
def privateWitnessInputs {planBytes callBytes hash request credential}
    (execution : Execution planBytes callBytes hash request credential) : List Scalar :=
  execution.decoded.inputValues .private execution.assignment

theorem private_lane {planBytes callBytes hash request credential}
    (execution : Execution planBytes callBytes hash request credential) :
    privateWitnessInputs execution = [credential] :=
  execution.satisfies.privateInputs

private theorem reads_match {planBytes callBytes hash request credential}
    (planMatches : Impact.matchesPlan planBytes = Bool.true)
    (callMatches : checkCircuit callBytes = Bool.true)
    (execution : Execution planBytes callBytes hash request credential) :
    execution.registeredRead = request.registered ∧ execution.lockedRead = request.locked ∧
      execution.priorRead = request.prior := by
  have sameProgram := Except.ok.inj (execution.circuitDecoded.symm.trans (checkedCircuit_decodes callMatches))
  have sat := execution.satisfies
  rw [sameProgram] at sat
  have conditions := (circuit_sound hash request.beneficiary request.tag credential
    execution.registeredRead execution.lockedRead execution.priorRead execution.assignment execution.groups sat).1
  have priorWidth : execution.priorRead.val < 2 ^ 64 := by
    rw [conditions.2.2.2.2]
    decide
  have ran := execution.executed
  rw [Impact.run_bytes planBytes planMatches request.beneficiary request.tag execution.registeredRead
    execution.lockedRead execution.priorRead conditions.2.2.1 priorWidth, impact_execution] at ran
  split at ran
  · assumption
  · contradiction

/-- The public lane order, transcript, and payout depend on the beneficiary,
tag, and entering ledger. The output list is empty and every Impact group
is active. Neither the credential nor any intermediate witness enters the
observation after these public values are fixed. -/
theorem observation_exact {planBytes callBytes hash request credential}
    (ctx : EvalContext) (hashes : HashAgreement ctx hash)
    (planMatches : Impact.matchesPlan planBytes = Bool.true)
    (callMatches : checkCircuit callBytes = Bool.true)
    (execution : Execution planBytes callBytes hash request credential) :
    observe execution =
      ⟨[request.beneficiary, request.tag, request.registered, request.locked, request.prior],
        NativeState.groups (operations request.beneficiary request.tag request.registered request.locked request.prior),
        List.replicate 22 none, [],
        paid request.beneficiary request.tag request.registered request.locked request.prior⟩ := by
  have decoded := checkedCircuit_decodes callMatches
  have sameProgram := Except.ok.inj (execution.circuitDecoded.symm.trans decoded)
  obtain ⟨sameRegistration, sameFunding, sameCredit⟩ := reads_match planMatches callMatches execution
  obtain ⟨groupsEq, afterEq, _⟩ := artifacts_refine_source planBytes callBytes hash ctx hashes
    request.beneficiary request.tag credential request.registered request.locked request.prior
    execution.registeredRead execution.lockedRead execution.priorRead request.oldPayee
    execution.decoded execution.assignment execution.groups execution.after planMatches decoded execution.circuitDecoded
    execution.satisfies execution.executed
  have publicInputsEq := execution.satisfies.publicInputs
  change execution.decoded.inputValues .public execution.assignment =
    [request.beneficiary, request.tag, execution.registeredRead, execution.lockedRead, execution.priorRead] at publicInputsEq
  unfold observe
  rw [publicInputsEq, sameRegistration, sameFunding, sameCredit, groupsEq, afterEq, sameProgram]
  rfl

/-- Successful-only privacy permits two arbitrary satisfying witnesses and
two ledger runs for the same public request. Both observations are forced
to the same public value by refinement of the checked artifact pair. -/
theorem successful_only {planBytes callBytes hash request leftSecret rightSecret}
    (ctx : EvalContext) (hashes : HashAgreement ctx hash)
    (planMatches : Impact.matchesPlan planBytes = Bool.true)
    (callMatches : checkCircuit callBytes = Bool.true)
    (left : Execution planBytes callBytes hash request leftSecret)
    (right : Execution planBytes callBytes hash request rightSecret) :
    observe left = observe right :=
  (observation_exact ctx hashes planMatches callMatches left).trans
    (observation_exact ctx hashes planMatches callMatches right).symm

/-- The stronger observation also publishes the witness's private input lane. -/
def ExposesCredential (planBytes callBytes : ArtifactBytes.Bytes) (hash : Hash) : Prop :=
  ∀ (request : PublicRequest) (leftSecret rightSecret : Scalar)
    (left : Execution planBytes callBytes hash request leftSecret)
    (right : Execution planBytes callBytes hash request rightSecret),
    (observe left, privateWitnessInputs left) = (observe right, privateWitnessInputs right)

private def fixtureRequest : PublicRequest :=
  ⟨scalar 7, scalar 33, scalar 33, scalar 42, zero, zero⟩

/-- A bounded test double accepts two distinct credentials. It models oracle
agreement and supplies no claim about collisions in native Poseidon. -/
private def fixtureHash : Hash := fun _ => scalar 33

private def fixtureContext : EvalContext :=
  {modulus := Field.modulus, poseidon2 := fun _ _ _ => .ok 33}

private theorem fixtureAgreement : HashAgreement fixtureContext fixtureHash :=
  ⟨rfl, fun _ _ _ => rfl⟩

private theorem fixture_execution {planBytes callBytes}
    (planMatches : Impact.matchesPlan planBytes = Bool.true)
    (callMatches : checkCircuit callBytes = Bool.true)
    (credential : Scalar) :
    Nonempty (Execution planBytes callBytes fixtureHash fixtureRequest credential) := by
  have canonical : EligibilityEscrowProof.Canonical fixtureContext 7 33 credential.val :=
    ⟨rfl, by decide, by decide, credential.isLt⟩
  have accepted := (EligibilityEscrowProof.release_iff canonical (by decide : 33 < fixtureContext.modulus)
    (by decide : 42 ≤ EligibilityEscrowProof.maxAmount) (by decide : 0 ≤ EligibilityEscrowProof.maxAmount)
    0 [] _).mpr ⟨rfl, rfl, by decide, rfl, rfl, rfl⟩
  obtain ⟨p, w, decoded, sat, ran, _, _⟩ := source_executes_artifacts
    planBytes callBytes fixtureHash fixtureContext fixtureAgreement
    (scalar 7) (scalar 33) credential (scalar 33) (scalar 42) zero zero [] _
    (by decide) (by decide) planMatches callMatches accepted
  exact ⟨⟨p, w, scalar 33, scalar 42, zero, _, _, decoded, sat, ran⟩⟩

/-- Credentials 9 and 11 both pass the paired models on the same funded
state. An observer that publishes the private lane distinguishes them. -/
theorem exposing_credential_rejected {planBytes callBytes}
    (planMatches : Impact.matchesPlan planBytes = Bool.true)
    (callMatches : checkCircuit callBytes = Bool.true) :
    ¬ ExposesCredential planBytes callBytes fixtureHash := by
  intro claimed
  obtain ⟨left⟩ := fixture_execution planMatches callMatches (scalar 9)
  obtain ⟨right⟩ := fixture_execution planMatches callMatches (scalar 11)
  have privateEq := congrArg Prod.snd (claimed fixtureRequest (scalar 9) (scalar 11) left right)
  rw [private_lane, private_lane] at privateEq
  exact (by decide : [scalar 9] ≠ [scalar 11]) privateEq

end Noctium.EligibilityEscrowArtifactPrivacy
