import proofs.SDKCallerObservers

open Lean Noctium Noctium.Verification Noctium.Verification.NativeRelation
open Noctium.SDKPairComposition Noctium.SDKCallerObservers
open Noctium.SDKPairCallerImpact (Matches trace matchesPlan evaluatePlan)
open Noctium.SDKPairCallerVerification (privateFields embed Inspected Observation)

run_cmd do
  let env ← getEnv
  for root in [``publication, ``public_iff, ``oracle_input_iff, ``opening_visibility,
      ``selective_failure, ``noncanonical_refusal, ``claim_selector, ``transcript_iff, ``native_iff, ``policy_transfer] do
    unless (env.find? root).any (·.isTheorem) do
      throwError "missing caller observer theorem {root}"
    for ax in ← collectAxioms root do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unapproved axiom {ax} in {root}"

-- A constant test oracle gives two distinct private tapes a common accepted
-- trace. This tests a statement about the model, not the runtime hash.
example {plan call : Json} (matched : Matches plan)
    (checked : SDKPairCallerRelation.checked call = Bool.true) (route : List Nat) (ok : Address route)
    (a b : Forward) (different : a.opening ≠ b.opening) :
    privateFields a ≠ privateFields b ∧
      Inspected plan call (fun _ => zero) route a (trace route zero) ∧
      Inspected plan call (fun _ => zero) route b (trace route zero) := by
  refine ⟨?_, (SDKPairCallerVerification.native_iff plan call matched checked _ route ok a _).mpr rfl,
    (SDKPairCallerVerification.native_iff plan call matched checked _ route ok b _).mpr rfl⟩
  intro eq
  exact different (List.cons.inj eq).1

private def baseline : Forward := ⟨⟨0, by decide⟩, ⟨0, Bool.false⟩, 0⟩

private def inputs : List Forward :=
  [baseline, {baseline with opening := ⟨Field.modulus - 1, by decide⟩},
   {baseline with request := ⟨255, Bool.false⟩}, {baseline with request := ⟨0, Bool.true⟩},
   {baseline with expected := 255}]

private def addresses : List (List Nat) :=
  [List.replicate 32 0, 255 :: List.replicate 31 0, List.replicate 31 0 ++ [255]]

private structure Seen where
  route : List Nat
  digest : Nat
  source : List Nat × Option Observation
  groups : List (List Scalar)

/-- Hold the digest constant or return one selected input field. Compute
each observation from the source and the checked plan independently. -/
private def compareRuns (plan : Json) (slot : Option Nat) : Except String Nat := do
  let oracle := fun (xs : List Nat) => match slot with
    | none => 42
    | some i => xs[i]?.getD 0
  let hash : Hash := fun xs => match slot with
    | none => scalar 42
    | some i => xs[i]?.getD zero
  let ctx := withOracle fun xs => .ok (oracle xs)
  let mut samples : List Seen := []
  for route in addresses do
    for f in inputs do
      let source := publicView ctx route f
      let digest := oracle f.fields
      let some groups := evaluatePlan plan hash route f.opening (embed f.request.amount)
          (bit f.request.okay) (embed f.expected) | throw "checked caller plan failed"
      unless source == (route, some (route, operation, digest)) &&
          groups.length == 12 && groups == nativeView route (trace route (scalar digest)) do
        throw "source claim or ordered transcript disagreed"
      samples := ⟨route, digest, source, groups⟩ :: samples
  let mut count := 0
  for a in samples do
    for b in samples do
      let same := a.route == b.route && a.digest == b.digest
      unless (a.source == b.source) == same && (a.groups == b.groups) == same do
        throw "route and digest did not characterize both public views"
      count := count + 1
  pure count

private def refusals : Except String Unit := do
  let selected := withOracle fun xs =>
    if xs == baseline.fields then .ok 0 else .error "refused"
  let invalid := withOracle fun xs =>
    if xs == baseline.fields then .ok Field.modulus else .error "unavailable"
  for route in addresses do
    for f in inputs do
      unless (publicView selected route f).2.isSome == (f.fields == baseline.fields) do
        throw "the caller success bit lost the selected input distinction"
      unless publicView invalid route f == (route, none) && (published invalid f).isNone do
        throw "hash failure or noncanonical response published a claim"
      for other in addresses do
        unless (publicView invalid route baseline == publicView invalid other f) == (route == other) do
          throw "refusal hid a route change or exposed the error reason"

def main (args : List String) : IO Unit := do
  let [dir] := args | throw (IO.userError "expected SDK artifact directory")
  let readJson := fun (suffix : String) => do
    let path := System.FilePath.mk dir / ("TypedWitness.PairCaller.forward." ++ suffix)
    IO.ofExcept (Json.parse (← IO.FS.readFile path))
  let plan ← readJson "impact.json"
  let call ← readJson "zkir"
  unless matchesPlan plan && SDKPairCallerRelation.checked call do
    throw (IO.userError "unexpected caller Impact plan or circuit")
  let mut count := 0
  for slot in [none, some 0, some 1, some 2, some 3] do
    count := count + (← IO.ofExcept (compareRuns plan slot))
  unless count == 1125 do throw (IO.userError "incomplete caller controls")
  IO.ofExcept refusals
  IO.println s!"PairCaller.forward checked 10 observer theorems, {count} paired transcripts, selective failures and noncanonical refusals."
