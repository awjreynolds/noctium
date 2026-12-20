import proofs.SDKScalarRegistrationModel

namespace Noctium.SDKScalarRegistration

open SDKScalarVerification (subject)

private theorem registration_iff (c : Witness.Compiled) :
    matchesRegistration c = Bool.true ↔
      c.circuit = subject.entry.circuit ∧ SDKScalarReplay.callsOK c.calls = Bool.true := by
  simp only [matchesRegistration, Bool.and_eq_true, decide_eq_true_eq,
    SDKScalarCompilerAgreement.agrees_iff]
  constructor
  · rintro ⟨⟨name, circuit⟩, calls⟩
    rw [← name] at circuit
    exact ⟨circuit, calls⟩
  · rintro ⟨same, calls⟩
    rw [same]
    exact ⟨⟨rfl, rfl⟩, calls⟩

private theorem bound_iff (c : Witness.Compiled) : boundOK c = Bool.true ↔
    ∃ linked, bindClaim c = .ok linked ∧ SDKScalarControl.checked linked.plan = Bool.true := by
  unfold boundOK
  cases bindClaim c <;> simp

private theorem gate :
    checked = Bool.true ↔ SDKScalarCompilerAgreement.checked = Bool.true ∧
      ∃ c, Witness.compile TypedWitness.scalarProgram "scalar" "TypedWitness.scalarRelation" "" = .ok c ∧
        (c.circuit = subject.entry.circuit ∧ SDKScalarReplay.callsOK c.calls = Bool.true) ∧
        boundOK c = Bool.true := by
  unfold checked
  cases result : Witness.compile TypedWitness.scalarProgram "scalar" "TypedWitness.scalarRelation" "" <;>
    simp only [Bool.and_eq_true, registration_iff, Except.ok.injEq, exists_eq_left', reduceCtorEq,
      false_and, exists_false]

theorem preservation : Preservation := by
  unfold Preservation
  dsimp only
  rw [gate, SDKScalarBody.exact_program, SDKScalarCompilerAgreement.checked_iff]
  constructor
  · rintro ⟨⟨a, admitted, same⟩, c, compiled, ⟨quote, calls⟩, linkedOK⟩
    obtain ⟨linked, bind, control⟩ := (bound_iff c).mp linkedOK
    refine ⟨rfl, SDKScalarSourceReconstruction.exact_declaration, SDKScalarElaboration.expanded,
      c, a, linked, compiled, admitted, bind, control, ?_, quote, ?_, calls, ?_, ?_, ?_, ?_⟩
    · rw [quote]
      with_unfolding_all rfl
    · rw [quote]
      exact same
    · rw [quote]
      exact SDKScalarElaboration.arguments.1
    · with_unfolding_all rfl
    · with_unfolding_all rfl
    intro r
    refine ⟨?_, (SDKScalarControlElaboration.calls_exact r).1,
      SDKScalarElaboration.source_iff r, ?_, ?_, ?_⟩
    · rw [quote]
      with_unfolding_all rfl
    · intro n trace journal
      rw [SDKScalarControlElaboration.completed_iff linked.plan control,
        (SDKScalarControlElaboration.calls_exact r).2.2,
        (SDKScalarControlElaboration.compact_writes n).2]
    · rw [SDKScalarControlElaboration.refused_iff linked.plan control,
        (SDKScalarControlElaboration.calls_exact r).2.2]
    intro ctx modulus old
    rw [quote]
    refine ⟨SDKScalarSourceReconstruction.execution _ _ _, ?_,
      SDKScalarElaboration.preservation ctx modulus r old, ?_⟩
    · simp only [SDKScalarCompilerAgreement.run, admitted, Bind.bind, Except.bind, same]
    · rw [SDKScalarElaboration.refused ctx modulus]
      change (subject.entry.run ctx r.env (SDKScalarVerification.ledger old)).toOption = none ↔ _
      cases subject.entry.run ctx r.env (SDKScalarVerification.ledger old) with
      | error => simp [Except.toOption]
      | ok pair => cases pair; simp [Except.toOption]
  · rintro ⟨_, _, _, c, a, linked, compiled, admitted, bind, control, _, quote, same, calls, _⟩
    rw [quote] at same
    exact ⟨⟨a, admitted, same⟩, c, compiled, ⟨quote, calls⟩,
      (bound_iff _).mpr ⟨linked, bind, control⟩⟩

end Noctium.SDKScalarRegistration
