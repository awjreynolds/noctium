import tests.EitherKey.EachHash
import tests.EitherKey.Literals
import proofs.EitherKeyKernel

namespace EitherKeyRefusals

open EitherKeyKernel EitherKeyLiterals EitherKeyRules EitherKeyTest
open Noctium.Verification.NativeRelation (Hash Scalar one scalar zero)

def transient : Hash := fun _ => one

def shows (tried : Except String Run) (extra : List Scalar) : Bool :=
  match tried with
  | .ok run => decide ((run.view.fields.drop 29).take 9 = extra)
  | .error _ => false

def leakRun (natives : Table) (code : Bytes32) : Except String Run :=
  attempt leak id transient start fun _ => tabled natives "%v60" code

def extraRead : List Scalar := [0x30, 0x50, 1, 1, 2, 0x0c, 1, 1, 0].map scalar

theorem first_code_reads : shows (leakRun nativesA codeA) extraRead = true := by decide +kernel

theorem second_code_skips : shows (leakRun nativesB codeB) (List.replicate 9 zero) = true := by
  decide +kernel

theorem shown_run {tried : Except String Run} {extra : List Scalar}
    (shown : shows tried extra = true) :
    ∃ run, tried = .ok run ∧ (run.view.fields.drop 29).take 9 = extra := by
  cases tried with
  | ok run => exact ⟨run, rfl, of_decide_eq_true shown⟩
  | error _ => contradiction

theorem leak_refuted_for_one_hash :
    ¬ EitherKeyAddedAfterFreeze.ViewDependsOnStateForEachHash leak := by
  intro rule
  obtain ⟨view, fixed⟩ := rule id
  obtain ⟨left, one_, reads⟩ := shown_run first_code_reads
  obtain ⟨right, other, skips⟩ := shown_run second_code_skips
  rw [fixed _ _ _ (attempt_runs one_), ← fixed _ _ _ (attempt_runs other), skips] at reads
  exact absurd reads (by decide)

theorem leak_refuted : ¬ ViewDependsOnStateAlone leak :=
  fun rule => leak_refuted_for_one_hash (EitherKeyAddedAfterFreeze.frozen_implies_each rule)

theorem both_codes_open : Opens id start codeA ∧ Opens id start codeB :=
  ⟨⟨rfl, .inl rfl⟩, rfl, .inr rfl⟩

theorem conjunction_refused : Noctium.EffectCall.check EitherKey.state stop both = false := by
  decide +kernel

def disjunction : OpenZeppelinPort.ConfidentialTokenNative.Step :=
  .base (.shared (.scalar (.select (.reference "%v72") (.immediate one) (.reference "%v73") "%v74")))

def conjunction : OpenZeppelinPort.ConfidentialTokenNative.Step :=
  .base (.shared (.scalar (.mul (.reference "%v72") (.reference "%v73") "%v74")))

open Noctium.EffectCall in
def matched (circuit : List UInt8) : Except String (List Nat × List Nat) := do
  let steps ← circuitRows circuit
  let original ← circuitRows EitherKeyBytes.circuit
  let some inputs := compileInputs steps stop.circuit.inputs | throw "no inputs"
  let effects := conditional stop
  let fitting := (List.range effects.length).filter fun n =>
    (compileItems steps EitherKey.state (opening stop) inputs.binds (effects.take (n + 1))).isSome
  return (fitting, (List.range (max steps.length original.length)).filter fun i =>
    steps[i]? != original[i]?)

run_cmd do
  let (all, none_) ← Lean.ofExcept (matched EitherKeyBytes.circuit)
  let (some_, rows) ← Lean.ofExcept (matched both)
  unless all == List.range 6 && none_.isEmpty do throwError "the original does not fit: {all}"
  unless some_ == List.range 4 && rows == [148] do
    throwError "another refusal: effects {some_} fit, rows {rows} differ"
  let row (circuit : List UInt8) := (Noctium.EffectCall.circuitRows circuit).toOption.bind (·[148]?)
  unless row EitherKeyBytes.circuit == some disjunction && row both == some conjunction do
    throwError "row 148 is not the disjunction"
  Lean.logInfo "decoded row 148, the disjunction, no longer matches effect 4, the code assertion"
  if let some file := ← IO.getEnv "EITHER_KEY_BOTH" then
    IO.FS.writeBinFile file ⟨both.toArray⟩

run_cmd do
  for root in [``leak_refuted_for_one_hash, ``leak_refuted, ``both_codes_open, ``conjunction_refused] do
    let used ← Lean.collectAxioms root
    Lean.logInfo m!"{root}: {used}"
    for assumed in used do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains assumed do
        throwError "unapproved axiom {assumed} in {root}"

end EitherKeyRefusals
