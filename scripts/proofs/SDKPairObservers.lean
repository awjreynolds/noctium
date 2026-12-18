import proofs.SDKPairObservers

open Lean Noctium Noctium.Verification Noctium.SDKPairObservers
open Noctium.SDKPairWitnessVerification (Pair Request)
open Noctium.SDKPairWitnessControl (interpret)
open Noctium.SDKPairArgumentsVerification (committedFields privateFields selectedArguments)

run_cmd do
  let env ← getEnv
  for root in [``status_iff, ``scope_iff, ``successful_sources, ``all_outcomes_refuted,
      ``stages_iff, ``provider_iff, ``opened_iff, ``successful_native] do
    unless (env.find? root).any (·.isTheorem) do
      throwError "missing pair observer theorem {root}"
    for ax in ← collectAxioms root do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unapproved axiom {ax} in {root}"

private def context : EvalContext :=
  {modulus := Field.modulus, poseidon2 := fun _ _ _ => .error "unused"}

private def caller (p : AuditPolicy) (r : Request) :=
  (outcome p context 17 r).toOption.map fun (outputs, after) => (outputs, after.cells)

private def verify (a b : Request) : Except String Unit := do
  let passed := fun (r : Request) => r.answer.amount == r.expected && r.answer.okay
  let sameStatus := passed a == passed b
  let sameRequest := a.request.amount == b.request.amount && a.request.okay == b.request.okay
  let sameReply := a.answer.amount == b.answer.amount && a.answer.okay == b.answer.okay
  for policy in [SDKPairWitnessVerification.policy, SDKPairArgumentsVerification.policy] do
    let left := caller policy a
    let right := caller policy b
    unless left.isSome == passed a && right.isSome == passed b &&
        (left == right) == sameStatus do
      throw "source exit disagreed with the scoped observation"
  let left := interpret a
  let right := interpret b
  unless (left.disclosed == right.disclosed) == sameStatus &&
      (left.writes == right.writes) == sameStatus &&
      (left.providerView == right.providerView) == (sameRequest && sameReply) do
    throw "provider traffic, disclosure or staged journal disagreed"
  if passed a && passed b then
    -- These are decoded fields. No public digest or opening proof is read.
    for r in [a, b] do
      let args := (committedFields r).map fun x => Value.native x.val
      unless (selectedArguments r.env).map (List.map Prod.snd) == some args do
        throw "opened argument order disagreed with the source"
    unless (committedFields a == committedFields b) == sameRequest &&
        privateFields a == privateFields b && (left.providerView == right.providerView) == sameRequest do
      throw "opened argument distinction disagreed with provider traffic"

private def casesFor (x : Fin 256) : List Request := Id.run do
  let mut samples := []
  let other : Fin 256 := if x = 0 then 1 else 0
  -- Include both permutations and change each request field independently.
  for request in [Pair.mk 0 Bool.false, Pair.mk 1 Bool.false,
      Pair.mk 0 Bool.true, Pair.mk 1 Bool.true] do
    for amount in [x, other] do
      for flag in [Bool.true, Bool.false] do
        samples := (⟨x, request, ⟨amount, flag⟩⟩ : Request) :: samples
  return samples

def main (args : List String) : IO Unit := do
  let [dir] := args | throw (IO.userError "expected SDK artifact directory")
  let readFile := fun (name suffix : String) =>
    IO.FS.readFile (System.FilePath.mk dir / ("TypedWitness." ++ name ++ ".claim." ++ suffix))
  let readJson := fun name suffix => do IO.ofExcept (Json.parse (← readFile name suffix))
  let control ← readJson "PairWitness" "witness.control.json"
  let binding ← readFile "PairWitness" "witness.json"
  let circuit ← readJson "PairWitness" "zkir"
  let plan ← readJson "PairCallArguments" "impact.json"
  let call ← readJson "PairCallArguments" "zkir"
  unless SDKPairWitnessControl.checked control binding circuit &&
      SDKPairArgumentsImpact.matchesPlan plan && SDKPairArgumentsRelation.checked call do
    throw (IO.userError "unexpected pair control, Impact plan or call circuit")
  let mut count := 0
  for x in [0, 7, 255] do
    let samples := casesFor x
    for a in samples do
      for b in samples do
        IO.ofExcept (verify a b)
        count := count + 1
  unless count == 768 do throw (IO.userError "incomplete pair observer controls")
  IO.println s!"Pair observers checked 8 theorems and {count} two-run cases at public values 0, 7 and 255."
