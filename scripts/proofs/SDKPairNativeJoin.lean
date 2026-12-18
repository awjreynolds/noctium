import proofs.SDKPairNativeJoin

open Lean Noctium Noctium.Verification Noctium.Verification.NativeRelation
open Noctium.SDKPairNativeJoin Noctium.SDKPairComposition
open Noctium.SDKPairArgumentsVerification (subject ledger embed)

run_cmd do
  let env ← getEnv
  for root in [``check_iff, ``complete, ``reconstruct, ``preserves, ``public_iff, ``opened_iff,
      ``oracle_mismatch, ``collision, ``full_iff, ``opened_limit] do
    unless (env.find? root).any (·.isTheorem) do
      throwError "missing native pair join theorem {root}"
    for ax in ← collectAxioms root do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unapproved axiom {ax} in {root}"

-- Deterministic test functions. The offer oracle need only agree on the
-- particular four ordered inputs selected by the two calls.
private def digest (ns : List Nat) := ns.foldl (fun n x => 257 * n + x) 0 % Field.modulus
private def callerHash : Hash := fun xs => scalar (digest (xs.map Fin.val))

private def routings := [List.replicate 32 0, List.range 32, List.replicate 32 255]

private def entries : List Forward :=
  [⟨one, ⟨0, Bool.true⟩, 0⟩, ⟨scalar 101, ⟨1, Bool.false⟩, 7⟩,
   ⟨scalar (Field.modulus - 1), ⟨255, Bool.true⟩, 255⟩]

/-- Execute the source read and claim inspection, run the callee source
entry independently and supply its actual return to the join. -/
private def exercise (plan : Json) (route : List Nat) (f : Forward) : Except String Unit := do
  let ctx := SDKCallerObservers.withOracle fun ns => .ok (digest ns)
  let (target, op, value) ← SDKPairCallerVerification.evaluate ctx f route
  let r := SDKPairNativeJoin.request f
  let (out, _) ← subject.entry.run ctx r.env (ledger 19)
  let some payload := calleeFields f.opening r.env out | throw "missing source callee fields"
  let [opening, amount, flag, returned] := payload.map scalar | throw "wrong callee payload"
  let x := embed f.expected
  let some seen := SDKPairCallerImpact.evaluatePlan plan callerHash route f.opening
      (embed f.request.amount) (bit f.request.okay) x | throw "missing caller groups"
  let t : Frame := ⟨SDKPairCallerReconstruction.encode route f, seen, target, opening,
    ⟨[x], [x, one]⟩, [amount, flag], [returned], x, x, scalar value⟩
  let offer : Hash := fun xs => if xs == payload.map scalar then scalar value else zero
  unless op == EntryPointHash.hash subject.entry.name && target == route && seen.length == 12 &&
      check callerHash offer t do throw "failed to join source and decoded calls"
  let other := scalar (value + 1)
  if check callerHash (fun _ => other) t then throw "accepted inconsistent offer oracle"
  let some claim := seen[7]? | throw "missing claim"
  for bad in [{t with target := route.set 31 (((route[31]?.getD 0) + 1) % 256)},
      {t with opening := scalar (opening.val + 1)}, {t with commitment := other},
      {t with groups := seen.set 7 (claim.set 10 other)},
      {t with callerTape := ⟨t.callerTape.publicValues, t.callerTape.privateValues.tail⟩},
      {t with calleeTape := ⟨[x], [x, zero]⟩}, {t with header := [amount, scalar 2]},
      {t with header := [scalar 256, flag]}, {t with returns := []},
      {t with proposed := scalar (x.val + 1)}] do
    if check callerHash offer bad then throw "accepted altered pair"

/-- Each typed callee header passes independently with the same public
input, reply, return, state and synthetic digest. Only one matches the
caller's private input vector. -/
private def collisions : Except String Unit := do
  let h : Hash := fun _ => one
  let route := List.range 32
  let base := emit route ⟨one, ⟨1, Bool.false⟩, 7⟩ one
  let other := emit route ⟨scalar 2, ⟨1, Bool.false⟩, 7⟩ one
  unless check h h base && check h h other && base.opening != other.opening &&
      openedView base == openedView other do throw "opening comparison failed"
  let mut linked := 0
  for amount in [:256] do
    for flag in [Bool.false, Bool.true] do
      let header := [scalar amount, bit flag]
      let crossed := {base with header}
      let candidate := emit route ⟨one, ⟨Fin.ofNat 256 amount, flag⟩, 7⟩ one
      let same := amount == 1 && !flag
      unless check h h candidate && legs h crossed && candidate.header == header &&
          h crossed.callerTape.privateValues == h crossed.preimage &&
          publicView base == publicView candidate &&
          (openedView base == openedView candidate) == same &&
          check h h crossed == same do throw "wrong collision or observer classification"
      if check h h crossed then linked := linked + 1
  unless linked == 1 do throw "unexpected accepted header count"

def main (args : List String) : IO Unit := do
  let [dir] := args | throw (IO.userError "expected SDK artifact directory")
  let load := fun (stem suffix : String) => do
    let path := System.FilePath.mk dir / ("TypedWitness." ++ stem ++ "." ++ suffix)
    IO.ofExcept (Json.parse (← IO.FS.readFile path))
  let callerPlan ← load "PairCaller.forward" "impact.json"
  let callerCall ← load "PairCaller.forward" "zkir"
  let calleePlan ← load "PairCallArguments.claim" "impact.json"
  let calleeCall ← load "PairCallArguments.claim" "zkir"
  let valid := fun cp cc ap ac => SDKPairCallerImpact.matchesPlan cp &&
    SDKPairCallerRelation.checked cc && SDKPairArgumentsImpact.matchesPlan ap &&
    SDKPairArgumentsRelation.checked ac
  unless valid callerPlan callerCall calleePlan calleeCall do
    throw (IO.userError "wrong native pair artifacts")
  if valid calleePlan callerCall callerPlan calleeCall ||
      valid callerPlan calleeCall calleePlan callerCall then
    throw (IO.userError "accepted crossed pair artifacts")
  for route in routings do
    for f in entries do IO.ofExcept (exercise callerPlan route f)
  IO.ofExcept collisions
  IO.println "native pair join: 10 roots, 9 source comparisons, 99 refusals, 1/512 colliding headers linked"
