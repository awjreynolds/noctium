import proofs.SDKPairWitnessReconstruction

open Lean Noctium Noctium.Verification Noctium.Verification.NativeRelation
open Noctium.SDKPairWitnessImpact Noctium.SDKPairWitnessReconstruction

run_cmd do
  let env ← getEnv
  for root in [``operand_bounds, ``accepted_raw_iff, ``request_unique, ``reconstruct, ``checkInputs_iff] do
    unless (env.find? root).any (·.isTheorem) do
      throwError "missing PairWitness reconstruction theorem {root}"
    for ax in ← Lean.collectAxioms root do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unapproved axiom {ax} in {root}"

private def fields (expected amount flag answer okay : Nat) : InputStreams :=
  ⟨[scalar expected], [scalar amount, scalar flag, scalar answer, scalar okay]⟩

-- Distinct private requests give the same public result and successor. An old
-- cell of 256 also succeeds because the operation overwrites it without a read.
example {plan call : Json} (matched : Matches plan)
    (checked : SDKPairWitnessRelation.checked call = Bool.true) (hash : Hash) :
    (fields 7 0 0 7 1).privateValues ≠ (fields 7 255 1 7 1).privateValues ∧
    RawAccepted plan call hash (scalar 256) (scalar 7) (scalar 7) (fields 7 0 0 7 1)
      (successor (scalar 7)) ∧
    RawAccepted plan call hash (scalar 256) (scalar 7) (scalar 7) (fields 7 255 1 7 1)
      (successor (scalar 7)) ∧
    ¬ ∃ old : Fin 256, SDKPairWitnessVerification.embed old = scalar 256 := by
  refine ⟨by decide, (accepted_raw_iff matched checked).mpr ?_,
    (accepted_raw_iff matched checked).mpr ?_, ?_⟩
  · exact ⟨rfl, by decide, ⟨zero, zero, by decide, by decide, rfl⟩, rfl, rfl⟩
  · exact ⟨rfl, by decide, ⟨scalar 255, one, by decide, by decide, rfl⟩, rfl, rfl⟩
  · rintro ⟨old, h⟩
    have eq : old.val = 256 := congrArg (fun x : Scalar => x.val) h
    exact (Nat.ne_of_lt old.isLt) eq

private def valid : List (InputStreams × Scalar × Scalar) :=
  [(fields 0 255 0 0 1, zero, zero), (fields 7 0 0 7 1, scalar 7, scalar 7),
   (fields 7 255 1 7 1, scalar 7, scalar 7), (fields 255 255 1 255 1, scalar 255, scalar 255)]

private def invalid : List (InputStreams × Scalar × Scalar) :=
  let x := scalar 7
  let good := fields 7 0 0 7 1
  let wide := scalar 256
  [(fields 256 0 0 256 1, wide, wide), (fields 7 256 0 7 1, x, x),
   (fields 7 0 2 7 1, x, x), (fields 7 0 0 256 1, x, x),
   (fields 7 0 0 7 2, x, x), (fields 7 0 0 7 0, x, x), (fields 7 0 0 6 1, x, x),
   (fields 7 0 0 1 7, x, x), (fields 7 0 0 7 (Field.modulus - 1), x, x),
   (⟨[], good.privateValues⟩, x, x), (⟨[x, x], good.privateValues⟩, x, x),
   (⟨[x], []⟩, x, x), (⟨[x], [zero]⟩, x, x), (⟨[x], [zero, zero, x]⟩, x, x),
   (⟨[x], good.privateValues ++ [zero]⟩, x, x),
   (good, zero, x), (good, x, zero), (good, wide, x), (good, x, wide)]

private def check (test : InputStreams × Scalar × Scalar) : _root_.Bool :=
  checkInputs test.1 test.2.1 test.2.2

example : valid.all check = Bool.true ∧ invalid.any check = Bool.false := by decide

def main (args : List String) : IO Unit := do
  let [dir] := args | throw (IO.userError "expected SDK artifact directory")
  let loadArtifact := fun (suffix : String) => do
    let path := System.FilePath.mk dir / ("TypedWitness.PairWitness.claim." ++ suffix)
    IO.ofExcept (Json.parse (← IO.FS.readFile path))
  let plan ← loadArtifact "impact.json"
  let call ← loadArtifact "zkir"
  unless identified plan && ImpactScheduleComparison.«matches» 4 plan referencePlan &&
      SDKPairWitnessRelation.checked call do
    throw (IO.userError "unexpected PairWitness circuit or Impact plan")
  unless valid.all check && !(invalid.any check) do
    throw (IO.userError "PairWitness field stream reconstruction failed")
  IO.println s!"PairWitness.claim reconstruction checked 5 theorems, {valid.length} valid streams and {invalid.length} refusals."
