import Noctium.Witness

namespace Noctium.Witness.Semantics
open Helpers

/-- All term positions in source order. A branch contributes its condition and
both source arms. A loop contributes its body once. This is a lexical inventory.
The actual host schedule depends on execution. -/
def expressionSchedule : List Statement → List Term
  | [] => []
  | .bind _ _ value :: rest => value :: expressionSchedule rest
  | .evaluate value :: rest => value :: expressionSchedule rest
  | .assert value _ :: rest => value :: expressionSchedule rest
  | .return value :: _ => value.toList
  | .stage _ _ _ value :: rest => value :: expressionSchedule rest
  | .readCell .. :: rest => expressionSchedule rest
  | .writeCell _ _ value :: rest => value :: expressionSchedule rest
  | .readMap _ _ _ _ key :: rest | .readMember _ _ _ _ key :: rest =>
      key :: expressionSchedule rest
  | .writeMap _ _ _ key value :: rest => key :: value :: expressionSchedule rest
  | .forRange _ _ _ body :: rest => expressionSchedule body ++ expressionSchedule rest
  | .emitEvent _ payload :: rest => payload :: expressionSchedule rest
  | .claimShielded _ digest :: rest => digest :: expressionSchedule rest
  | .claimContractCall address entryPointHash commitment :: rest =>
      address :: entryPointHash :: commitment :: expressionSchedule rest
  | .branch condition yes no :: rest =>
      condition :: expressionSchedule yes ++ expressionSchedule no ++ expressionSchedule rest
termination_by body => sizeOf body

/-- Static witness-call occurrences follow expression child order. This list
preserves call sites; runtime invocation counts still depend on branch choices. -/
def witnessOccurrences : Term → List (String × String)
  | .witnessCall site name arguments =>
      arguments.flatMap witnessOccurrences ++ [(site, name)]
  | .binary _ left right | .boolAnd left right | .boolOr left right | .boolXor left right
  | .ult left right | .eq left right | .poseidon2 _ left right
  | .andThen left right | .orElse left right | .index left right =>
      witnessOccurrences left ++ witnessOccurrences right
  | .curve _ arguments | .bytes _ arguments => arguments.flatMap witnessOccurrences
  | .cast _ value | .castNominalUInt _ value | .castNominalField _ value | .disclose _ value | .effect _ _ value | .bytesAt value _
  | .at _ value | .project value _ => witnessOccurrences value
  | .select condition yes no | .ite condition yes no =>
      witnessOccurrences condition ++ witnessOccurrences yes ++ witnessOccurrences no
  | .call _ arguments | .composite _ arguments => arguments.flatMap witnessOccurrences
  | _ => []

def scheduledWitnessOccurrences (body : List Statement) : List (String × String) :=
  (expressionSchedule body).flatMap witnessOccurrences

/-- A proof induction measure counting statements and nested branch bodies. -/
def statementWeight : List Statement → Nat
  | [] => 0
  | .branch _ yes no :: rest => 1 + statementWeight yes + statementWeight no + statementWeight rest
  | .forRange _ _ _ body :: rest => 1 + statementWeight body + statementWeight rest
  | _ :: rest => 1 + statementWeight rest
termination_by body => sizeOf body

/-- Replacing a private stage with evaluation preserves the exact ordered source
term positions, including nested branches and the value used by the stage. -/
theorem eraseStages_preserves_expressionSchedule (body : List Statement) :
    expressionSchedule (eraseStages body) = expressionSchedule body := by
  have helper : ∀ n (body : List Statement), statementWeight body = n →
      expressionSchedule (eraseStages body) = expressionSchedule body := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro body sizeEq
      cases body with
      | nil => simp [eraseStages, expressionSchedule] at sizeEq ⊢
      | cons statement rest =>
        cases statement with
        | bind name type value =>
          have hr := ih (statementWeight rest) (by rw [← sizeEq]; simp [statementWeight]) rest rfl
          simpa [eraseStages, expressionSchedule] using hr
        | evaluate value =>
          have hr := ih (statementWeight rest) (by rw [← sizeEq]; simp [statementWeight]) rest rfl
          simpa [eraseStages, expressionSchedule] using hr
        | assert value message =>
          have hr := ih (statementWeight rest) (by rw [← sizeEq]; simp [statementWeight]) rest rfl
          simpa [eraseStages, expressionSchedule] using hr
        | «return» value => cases value <;> simp [eraseStages, expressionSchedule]
        | stage capability key type value =>
          have hr := ih (statementWeight rest) (by rw [← sizeEq]; simp [statementWeight]) rest rfl
          simpa [eraseStages, expressionSchedule] using hr
        | readCell state destination type =>
          have hr := ih (statementWeight rest) (by rw [← sizeEq]; simp [statementWeight]) rest rfl
          simpa [eraseStages, expressionSchedule] using hr
        | writeCell state type value =>
          have hr := ih (statementWeight rest) (by rw [← sizeEq]; simp [statementWeight]) rest rfl
          simpa [eraseStages, expressionSchedule] using hr
        | readMap state destination keyTy valueTy key =>
          have hr := ih (statementWeight rest) (by rw [← sizeEq]; simp [statementWeight]) rest rfl
          simpa [eraseStages, expressionSchedule] using hr
        | readMember state destination keyTy valueTy key =>
          have hr := ih (statementWeight rest) (by rw [← sizeEq]; simp [statementWeight]) rest rfl
          simpa [eraseStages, expressionSchedule] using hr
        | writeMap state keyTy valueTy key value =>
          have hr := ih (statementWeight rest) (by rw [← sizeEq]; simp [statementWeight]) rest rfl
          simpa [eraseStages, expressionSchedule] using hr
        | forRange index start stop loopBody =>
          have hb := ih (statementWeight loopBody)
            (by rw [← sizeEq]; simp [statementWeight]; omega) loopBody rfl
          have hr := ih (statementWeight rest)
            (by rw [← sizeEq]; simp [statementWeight]; omega) rest rfl
          simp [eraseStages, expressionSchedule, hb, hr]
        | emitEvent kind payload =>
          have hr := ih (statementWeight rest) (by rw [← sizeEq]; simp [statementWeight]) rest rfl
          simpa [eraseStages, expressionSchedule] using hr
        | claimShielded kind digest =>
          have hr := ih (statementWeight rest) (by rw [← sizeEq]; simp [statementWeight]) rest rfl
          simpa [eraseStages, expressionSchedule] using hr
        | claimContractCall address entryPointHash commitment =>
          have hr := ih (statementWeight rest) (by rw [← sizeEq]; simp [statementWeight]) rest rfl
          simpa [eraseStages, expressionSchedule] using hr
        | branch condition yes no =>
          have hy := ih (statementWeight yes) (by rw [← sizeEq]; simp [statementWeight]; omega) yes rfl
          have hn := ih (statementWeight no) (by rw [← sizeEq]; simp [statementWeight]; omega) no rfl
          have hr := ih (statementWeight rest) (by rw [← sizeEq]; simp [statementWeight]; omega) rest rfl
          simp [eraseStages, expressionSchedule, hy, hn, hr, List.append_assoc]
  exact helper (statementWeight body) body rfl

/-- The native compiler receives the program produced by the actual Witness
erasure, declaration by declaration. -/
theorem eraseProgram_uses_eraseStages (program : Program) :
    (Noctium.Witness.eraseProgram program).declarations =
      program.declarations.map fun declaration =>
        {declaration with body := eraseStages declaration.body} := rfl

theorem eraseStages_preserves_witnessOccurrences (body : List Statement) :
    scheduledWitnessOccurrences (eraseStages body) = scheduledWitnessOccurrences body := by
  simp [scheduledWitnessOccurrences, eraseStages_preserves_expressionSchedule]

/-- Applying any deterministic evaluator to the scheduled terms yields the
same ordered observations. In particular, a first failing expression stays at
the same position. The evaluator is an explicit oracle here, not a claim about
the external Control runtime or a proof that the circuit compiler is correct. -/
theorem eraseStages_preserves_oracleObservations
    (body : List Statement) (evaluate : Term → Except ε α) :
    (expressionSchedule (eraseStages body)).map evaluate =
      (expressionSchedule body).map evaluate := by
  rw [eraseStages_preserves_expressionSchedule]

/-- A sequential reference runner stops at the first failed term. This models
ordered evaluation of the schedule only. It does not model branch selection,
state writes, or the compiler's native runtime. -/
def runUntilError (evaluate : Term → Except ε α) : List Term → Except ε (List α)
  | [] => .ok []
  | term :: rest => do
    let value ← evaluate term
    let values ← runUntilError evaluate rest
    pure (value :: values)

theorem eraseStages_preserves_shortCircuitObservations
    (body : List Statement) (evaluate : Term → Except ε α) :
    runUntilError evaluate (expressionSchedule (eraseStages body)) =
      runUntilError evaluate (expressionSchedule body) := by
  rw [eraseStages_preserves_expressionSchedule]

/-- The erasure keeps pure evaluation and removes only write observations. This
small reference projection makes the stage boundary explicit. -/
inductive Observation where
  | evaluate (term : Term)
  | privateWrite (capability key : String) (type : ResultType) (value : Term)
  deriving Repr

def evaluatedObservations : List Observation → List Term
  | [] => []
  | .evaluate term :: rest => term :: evaluatedObservations rest
  | .privateWrite .. :: rest => evaluatedObservations rest

theorem evaluatedObservations_append (left right : List Observation) :
    evaluatedObservations (left ++ right) =
      evaluatedObservations left ++ evaluatedObservations right := by
  induction left with
  | nil => rfl
  | cons observation rest ih => cases observation <;>
      simp [evaluatedObservations, ih]

def stageObservations : List Statement → List Observation
  | [] => []
  | .bind _ _ value :: rest => .evaluate value :: stageObservations rest
  | .evaluate value :: rest => .evaluate value :: stageObservations rest
  | .assert value _ :: rest => .evaluate value :: stageObservations rest
  | .return value :: _ => value.toList.map Observation.evaluate
  | .stage capability key type value :: rest =>
      .evaluate value :: .privateWrite capability key type value :: stageObservations rest
  | .readCell .. :: rest => stageObservations rest
  | .writeCell _ _ value :: rest => .evaluate value :: stageObservations rest
  | .readMap _ _ _ _ key :: rest | .readMember _ _ _ _ key :: rest =>
      .evaluate key :: stageObservations rest
  | .writeMap _ _ _ key value :: rest =>
      .evaluate key :: .evaluate value :: stageObservations rest
  | .forRange _ _ _ body :: rest => stageObservations body ++ stageObservations rest
  | .emitEvent _ payload :: rest => .evaluate payload :: stageObservations rest
  | .claimShielded _ digest :: rest => .evaluate digest :: stageObservations rest
  | .claimContractCall address entryPointHash commitment :: rest =>
      .evaluate address :: .evaluate entryPointHash :: .evaluate commitment :: stageObservations rest
  | .branch condition yes no :: rest =>
      .evaluate condition :: stageObservations yes ++ stageObservations no ++ stageObservations rest
termination_by body => sizeOf body

def circuitObservations (body : List Statement) : List Observation :=
  (expressionSchedule body).map Observation.evaluate

theorem evaluatedObservations_map_evaluate (terms : List Term) :
    evaluatedObservations (terms.map Observation.evaluate) = terms := by
  induction terms with
  | nil => rfl
  | cons term rest ih => simp [evaluatedObservations, ih]

theorem stageObservations_preserve_evaluations (body : List Statement) :
    evaluatedObservations (stageObservations body) = expressionSchedule body := by
  have helper : ∀ n (body : List Statement), statementWeight body = n →
      evaluatedObservations (stageObservations body) = expressionSchedule body := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro body sizeEq
      cases body with
      | nil => simp [stageObservations, evaluatedObservations, expressionSchedule] at sizeEq ⊢
      | cons statement rest =>
        cases statement with
        | bind name type value =>
          have hr := ih (statementWeight rest) (by rw [← sizeEq]; simp [statementWeight]) rest rfl
          simpa [stageObservations, evaluatedObservations, expressionSchedule] using hr
        | evaluate value =>
          have hr := ih (statementWeight rest) (by rw [← sizeEq]; simp [statementWeight]) rest rfl
          simpa [stageObservations, evaluatedObservations, expressionSchedule] using hr
        | assert value message =>
          have hr := ih (statementWeight rest) (by rw [← sizeEq]; simp [statementWeight]) rest rfl
          simpa [stageObservations, evaluatedObservations, expressionSchedule] using hr
        | «return» value => cases value <;> simp [stageObservations, evaluatedObservations, expressionSchedule]
        | stage capability key type value =>
          have hr := ih (statementWeight rest) (by rw [← sizeEq]; simp [statementWeight]) rest rfl
          simpa [stageObservations, evaluatedObservations, expressionSchedule] using hr
        | readCell state destination type =>
          have hr := ih (statementWeight rest) (by rw [← sizeEq]; simp [statementWeight]) rest rfl
          simpa [stageObservations, evaluatedObservations, expressionSchedule] using hr
        | writeCell state type value =>
          have hr := ih (statementWeight rest) (by rw [← sizeEq]; simp [statementWeight]) rest rfl
          simpa [stageObservations, evaluatedObservations, expressionSchedule] using hr
        | readMap state destination keyTy valueTy key =>
          have hr := ih (statementWeight rest) (by rw [← sizeEq]; simp [statementWeight]) rest rfl
          simpa [stageObservations, evaluatedObservations, expressionSchedule] using hr
        | readMember state destination keyTy valueTy key =>
          have hr := ih (statementWeight rest) (by rw [← sizeEq]; simp [statementWeight]) rest rfl
          simpa [stageObservations, evaluatedObservations, expressionSchedule] using hr
        | writeMap state keyTy valueTy key value =>
          have hr := ih (statementWeight rest) (by rw [← sizeEq]; simp [statementWeight]) rest rfl
          simpa [stageObservations, evaluatedObservations, expressionSchedule] using hr
        | forRange index start stop loopBody =>
          have hb := ih (statementWeight loopBody)
            (by rw [← sizeEq]; simp [statementWeight]; omega) loopBody rfl
          have hr := ih (statementWeight rest)
            (by rw [← sizeEq]; simp [statementWeight]; omega) rest rfl
          simp only [stageObservations, expressionSchedule]
          rw [evaluatedObservations_append, hb, hr]
        | emitEvent kind payload =>
          have hr := ih (statementWeight rest) (by rw [← sizeEq]; simp [statementWeight]) rest rfl
          simpa [stageObservations, evaluatedObservations, expressionSchedule] using hr
        | claimShielded kind digest =>
          have hr := ih (statementWeight rest) (by rw [← sizeEq]; simp [statementWeight]) rest rfl
          simpa [stageObservations, evaluatedObservations, expressionSchedule] using hr
        | claimContractCall address entryPointHash commitment =>
          have hr := ih (statementWeight rest) (by rw [← sizeEq]; simp [statementWeight]) rest rfl
          simpa [stageObservations, evaluatedObservations, expressionSchedule] using hr
        | branch condition yes no =>
          have hy := ih (statementWeight yes) (by rw [← sizeEq]; simp [statementWeight]; omega) yes rfl
          have hn := ih (statementWeight no) (by rw [← sizeEq]; simp [statementWeight]; omega) no rfl
          have hr := ih (statementWeight rest) (by rw [← sizeEq]; simp [statementWeight]; omega) rest rfl
          simp only [stageObservations, expressionSchedule]
          change condition :: evaluatedObservations
              (stageObservations yes ++ stageObservations no ++ stageObservations rest) =
            condition :: (expressionSchedule yes ++ expressionSchedule no ++ expressionSchedule rest)
          congr 1
          rw [evaluatedObservations_append, evaluatedObservations_append, hy, hn, hr]
  exact helper (statementWeight body) body rfl

def privateWrites (observations : List Observation) : List Observation :=
  observations.filter fun observation => match observation with
    | .privateWrite .. => true
    | .evaluate .. => false

theorem privateWrites_append (left right : List Observation) :
    privateWrites (left ++ right) = privateWrites left ++ privateWrites right := by
  induction left with
  | nil => rfl
  | cons observation rest ih => cases observation <;>
      simp [privateWrites]

/-- Ordered private-write events present in the original source. Branches are
walked in lexical order, so this is a source frame inventory, not a runtime
branch trace. -/
def sourceStageEvents : List Statement → List Observation
  | [] => []
  | .return _ :: _ => []
  | .stage capability key type value :: rest =>
      .privateWrite capability key type value :: sourceStageEvents rest
  | .branch _ yes no :: rest =>
      sourceStageEvents yes ++ sourceStageEvents no ++ sourceStageEvents rest
  | .forRange _ _ _ body :: rest => sourceStageEvents body ++ sourceStageEvents rest
  | _ :: rest => sourceStageEvents rest
termination_by body => sizeOf body

theorem stageObservations_preserve_exact_write_frame (body : List Statement) :
    privateWrites (stageObservations body) = sourceStageEvents body := by
  have helper : ∀ n (body : List Statement), statementWeight body = n →
      privateWrites (stageObservations body) = sourceStageEvents body := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro body weightEq
      cases body with
      | nil => simp [stageObservations, privateWrites, sourceStageEvents]
      | cons statement rest =>
        cases statement with
        | bind name type value =>
            have hr := ih (statementWeight rest) (by rw [← weightEq]; simp [statementWeight]) rest rfl
            simpa [stageObservations, privateWrites, sourceStageEvents] using hr
        | evaluate value =>
            have hr := ih (statementWeight rest) (by rw [← weightEq]; simp [statementWeight]) rest rfl
            simpa [stageObservations, privateWrites, sourceStageEvents] using hr
        | assert value message =>
            have hr := ih (statementWeight rest) (by rw [← weightEq]; simp [statementWeight]) rest rfl
            simpa [stageObservations, privateWrites, sourceStageEvents] using hr
        | «return» value => simp [stageObservations, privateWrites, sourceStageEvents]
        | stage capability key type value =>
            have hr := ih (statementWeight rest) (by rw [← weightEq]; simp [statementWeight]) rest rfl
            simpa [stageObservations, privateWrites, sourceStageEvents] using hr
        | readCell state destination type =>
            have hr := ih (statementWeight rest) (by rw [← weightEq]; simp [statementWeight]) rest rfl
            simpa [stageObservations, privateWrites, sourceStageEvents] using hr
        | writeCell state type value =>
            have hr := ih (statementWeight rest) (by rw [← weightEq]; simp [statementWeight]) rest rfl
            simpa [stageObservations, privateWrites, sourceStageEvents] using hr
        | readMap state destination keyTy valueTy key =>
            have hr := ih (statementWeight rest) (by rw [← weightEq]; simp [statementWeight]) rest rfl
            simpa [stageObservations, privateWrites, sourceStageEvents] using hr
        | readMember state destination keyTy valueTy key =>
            have hr := ih (statementWeight rest) (by rw [← weightEq]; simp [statementWeight]) rest rfl
            simpa [stageObservations, privateWrites, sourceStageEvents] using hr
        | writeMap state keyTy valueTy key value =>
            have hr := ih (statementWeight rest) (by rw [← weightEq]; simp [statementWeight]) rest rfl
            simpa [stageObservations, privateWrites, sourceStageEvents] using hr
        | forRange index start stop loopBody =>
            have hb := ih (statementWeight loopBody)
              (by rw [← weightEq]; simp [statementWeight]; omega) loopBody rfl
            have hr := ih (statementWeight rest)
              (by rw [← weightEq]; simp [statementWeight]; omega) rest rfl
            simp only [stageObservations, sourceStageEvents]
            rw [privateWrites_append, hb, hr]
        | emitEvent kind payload =>
            have hr := ih (statementWeight rest) (by rw [← weightEq]; simp [statementWeight]) rest rfl
            simpa [stageObservations, privateWrites, sourceStageEvents] using hr
        | claimShielded kind digest =>
            have hr := ih (statementWeight rest) (by rw [← weightEq]; simp [statementWeight]) rest rfl
            simpa [stageObservations, privateWrites, sourceStageEvents] using hr
        | claimContractCall address entryPointHash commitment =>
            have hr := ih (statementWeight rest) (by rw [← weightEq]; simp [statementWeight]) rest rfl
            simpa [stageObservations, privateWrites, sourceStageEvents] using hr
        | branch condition yes no =>
            have hy := ih (statementWeight yes) (by rw [← weightEq]; simp [statementWeight]; omega) yes rfl
            have hn := ih (statementWeight no) (by rw [← weightEq]; simp [statementWeight]; omega) no rfl
            have hr := ih (statementWeight rest) (by rw [← weightEq]; simp [statementWeight]; omega) rest rfl
            simp only [stageObservations, sourceStageEvents]
            change privateWrites
                (stageObservations yes ++ stageObservations no ++ stageObservations rest) =
              sourceStageEvents yes ++ sourceStageEvents no ++ sourceStageEvents rest
            rw [privateWrites_append, privateWrites_append, hy, hn, hr]
  exact helper (statementWeight body) body rfl

/-- The source side retains ordered private writes. The circuit erasure retains
the exact evaluation stream and contributes no private-write observation. -/
theorem stageBoundary (body : List Statement) :
    evaluatedObservations (circuitObservations (eraseStages body)) =
      evaluatedObservations (stageObservations body) := by
  rw [circuitObservations, evaluatedObservations_map_evaluate,
    eraseStages_preserves_expressionSchedule, stageObservations_preserve_evaluations]

theorem circuitErasure_has_no_private_writes (body : List Statement) :
    privateWrites (circuitObservations (eraseStages body)) = [] := by
  simp [privateWrites, circuitObservations]

end Noctium.Witness.Semantics
