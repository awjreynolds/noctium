import contracts.Verification

open Noctium Noctium.Verification

namespace VerificationFixture

def wrongContractPolicy : AuditPolicy :=
  {policy with subject := {subject with contract := {contract with name := "DifferentContract"}}}

def wrongSpecPolicy : AuditPolicy :=
  {policy with subject := {subject with specification := {specification with postcondition := fun _ _ _ _ _ => True}}}

theorem irrelevant : True := True.intro
theorem oneApprovedAxiom : True = True := propext Iff.rfl
axiom untrustedFalse : False
theorem fromUserAxiom : FunctionalObligation policy := False.elim untrustedFalse
theorem admitted : FunctionalObligation policy := by sorry
theorem alsoAdmitted : FunctionalObligation policy := by admit
theorem nativeTruth : 2 + 2 = 4 := by native_decide
theorem fromNativeComputation : FunctionalObligation policy :=
  (fun (_ : 2 + 2 = 4) => functional) nativeTruth

run_cmd do
  let env ← Lean.getEnv
  match Audit.axiomsIn env `VerificationFixture.oneApprovedAxiom with
  | .ok axioms =>
    unless axioms == #[`propext] do
      throwError "actual axiom closure must exclude unused approved axioms"
  | .error message => throwError "axiom closure inspection failed: {message}"
  for proof in [`VerificationFixture.functional, `VerificationFixture.privacy] do
    let role := if proof == `VerificationFixture.functional then Audit.Role.functional else .privacy
    unless (Audit.check env `VerificationFixture.policy proof role).isOk do
      throwError "legitimate proof rejected"
  for (p, proof) in [(`VerificationFixture.wrongContractPolicy, `VerificationFixture.functional),
      (`VerificationFixture.wrongSpecPolicy, `VerificationFixture.functional),
      (`VerificationFixture.policy, `VerificationFixture.irrelevant)] do
    match Audit.check env p proof .functional with
    | .error "wrong_obligation" => pure ()
    | _ => throwError "wrong subject/specification/proposition accepted"
  for proof in [`VerificationFixture.fromUserAxiom, `VerificationFixture.admitted,
      `VerificationFixture.alsoAdmitted, `VerificationFixture.fromNativeComputation] do
    match Audit.check env `VerificationFixture.policy proof .functional with
    | .error message => unless message.startsWith "forbidden_axiom:" do throwError "unexpected axiom failure: {message}"
    | .ok _ => throwError "untrusted axiom accepted"

#guard_msgs (drop info) in
#noctium_register_functional functional for policy

#guard_msgs (drop info) in
#noctium_register_privacy privacy for policy

#print axioms functional
#print axioms privacy

run_cmd do
  let env ← Lean.getEnv
  unless (Audit.check env `VerificationFixture.releasingPolicy `VerificationFixture.releasingFunctional .functional).isOk do
    throwError "legitimate release functional proof rejected"
  match Audit.check env `VerificationFixture.releasingPolicy `VerificationFixture.releasingFunctional .privacy with
  | .error "wrong_obligation" => pure ()
  | _ => throwError "functional correctness was mistaken for privacy"

run_cmd do
  let env ← Lean.getEnv
  unless (Audit.check env `VerificationFixture.failurePolicy `VerificationFixture.failureFunctional .functional).isOk do
    throwError "failure-channel functional proof rejected"
  unless (Audit.check env `VerificationFixture.failurePolicy `VerificationFixture.failureSuccessfulPrivacy .privacy).isOk do
    throwError "successful-only privacy proof rejected"
  match Audit.check env `VerificationFixture.failureAllOutcomesPolicy `VerificationFixture.failureSuccessfulPrivacy .privacy with
  | .error "wrong_obligation" => pure ()
  | _ => throwError "successful-only privacy was mistaken for all-outcomes privacy"

#print axioms failureFunctional
#print axioms failureSuccessfulPrivacy
#print axioms failureNotAllOutcomesPrivate

end VerificationFixture
