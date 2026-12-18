import proofs.SDKPairArgumentsReconstruction

open Lean Noctium Noctium.Verification Noctium.Verification.NativeRelation
open Noctium.SDKPairArgumentsImpact Noctium.SDKPairArgumentsReconstruction
open Noctium.SDKPairArgumentsVerification (Request HeaderMatches)

run_cmd do
  let env ← getEnv
  for root in [``operand_bounds, ``accepted_raw_iff, ``free_arguments, ``request_unique,
      ``reconstruct, ``checkInputs_iff, ``checkHeader_iff] do
    unless (env.find? root).any (·.isTheorem) do
      throwError "missing PairCallArguments reconstruction theorem {root}"
    for ax in ← Lean.collectAxioms root do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unapproved axiom {ax} in {root}"

private def caller : Request := ⟨7, ⟨1, Bool.false⟩, ⟨7, Bool.true⟩⟩
private def streams : InputStreams := ⟨[scalar 7], [scalar 7, one]⟩

-- Swapping these two fields preserves both ranges. The same streams,
-- return and successor satisfy either header. Only one matches the caller.
example {plan call : Json} (matched : Matches plan)
    (checked : SDKPairArgumentsRelation.checked call = _root_.Bool.true) (hash : Hash) :
    RawAccepted plan call hash zero (scalar 7) (scalar 7) streams [one, zero] [scalar 7]
        (successor (scalar 7)) ∧
    RawAccepted plan call hash zero (scalar 7) (scalar 7) streams [zero, one] [scalar 7]
        (successor (scalar 7)) ∧
    HeaderMatches caller [one, zero] ∧ ¬ HeaderMatches caller [zero, one] := by
  have first : RawAccepted plan call hash zero (scalar 7) (scalar 7) streams
      [one, zero] [scalar 7] (successor (scalar 7)) :=
    (accepted_raw_iff matched checked).mpr
      ⟨rfl, by decide, ⟨one, zero, by decide, by decide, rfl⟩, rfl, rfl, rfl, rfl⟩
  exact ⟨first, free_arguments matched checked first 0 Bool.true,
    (checkHeader_iff _ _).mp (by decide), fun h => by
      have bad := (checkHeader_iff _ _).mpr h
      revert bad
      decide⟩

private structure Sample where
  raw : InputStreams
  args : List Scalar
  returns : List Scalar
  supplied : Scalar
  proposed : Scalar

private def sample (expected amount flag : Nat) : Sample :=
  let x := scalar expected
  ⟨⟨[x], [x, one]⟩, [scalar amount, scalar flag], [x], x, x⟩

private def check (s : Sample) : _root_.Bool :=
  checkInputs s.raw s.args s.returns s.supplied s.proposed

private def invalid : List Sample :=
  let s := sample 7 1 0
  let x := scalar 7
  let wide := scalar 256
  [sample 256 1 0, sample 7 256 1, sample 7 1 2, sample 7 1 (Field.modulus - 1),
   {s with args := []}, {s with args := [one]}, {s with args := [one, zero, zero]},
   {s with raw := ⟨[], [x, one]⟩}, {s with raw := ⟨[x, x], [x, one]⟩},
   {s with raw := ⟨[zero], [x, one]⟩}, {s with raw := ⟨[x], []⟩},
   {s with raw := ⟨[x], [x]⟩}, {s with raw := ⟨[x], [x, one, zero]⟩},
   {s with raw := ⟨[x], [one, zero, x, one]⟩}, {s with raw := ⟨[x], [one, x]⟩},
   {s with raw := ⟨[x], [x, zero]⟩}, {s with raw := ⟨[x], [x, scalar 2]⟩},
   {s with raw := ⟨[x], [zero, one]⟩}, {s with raw := ⟨[x], [wide, one]⟩},
   {s with returns := []}, {s with returns := [zero]}, {s with returns := [x, x]},
   {s with supplied := zero}, {s with proposed := zero},
   {s with supplied := wide}, {s with proposed := wide}]

example : check (sample 0 255 0) = Bool.true ∧ check (sample 255 0 1) = Bool.true ∧
    invalid.any check = Bool.false := by decide

def main (args : List String) : IO Unit := do
  let [dir] := args | throw (IO.userError "expected SDK artifact directory")
  let loadArtifact := fun (suffix : String) => do
    let path := System.FilePath.mk dir / ("TypedWitness.PairCallArguments.claim." ++ suffix)
    IO.ofExcept (Json.parse (← IO.FS.readFile path))
  let plan ← loadArtifact "impact.json"
  let call ← loadArtifact "zkir"
  unless matchesPlan plan && SDKPairArgumentsRelation.checked call do
    throw (IO.userError "unexpected PairCallArguments circuit or Impact plan")
  unless check (sample 0 255 0) && check (sample 255 0 1) && !(invalid.any check) do
    throw (IO.userError "PairCallArguments field stream reconstruction failed")
  for amount in [:256] do
    for flag in [0, 1] do
      let s := sample 7 amount flag
      unless check s && checkHeader caller s.args == (amount == 1 && flag == 0) do
        throw (IO.userError "PairCallArguments request and reply binding disagreed")
  IO.println s!"PairCallArguments.claim reconstruction checked 7 theorems, 512 headers for one reply, one caller match and {invalid.length} refusals."
