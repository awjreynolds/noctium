import proofs.SDKScalarImpact
import proofs.SDKScalarControlElaboration

open Lean Noctium.SDKScalarControlElaboration Noctium.SDKScalarControl
open Noctium.SDKScalarVerification (Request subject ledger)

run_cmd do
  let env ← getEnv
  for root in [``calls_exact, ``compact_writes, ``completed_iff, ``waiting_iff,
      ``failed_iff, ``refused_iff, ``erased_iff] do
    unless (env.find? root).any (·.isTheorem) do
      throwError "missing scalar control elaboration theorem {root}"
    for ax in ← collectAxioms root do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unapproved axiom {ax} in {root}"

private def context : Noctium.EvalContext :=
  {modulus := Noctium.Field.modulus, poseidon2 := fun _ _ _ => .error "unused"}

/-- Flip equality at each of the five reply positions independently.
A late cache mismatch must still precede a failed earlier lookup assertion. -/
private def exercise (control : Json) (x seed : Fin 256) (mask : Nat) : Except String Unit := do
  let change := fun (i : Nat) (n : Fin 256) => if mask.testBit i then n + 1 else n
  let r : Request := ⟨x, seed, change 0 1, change 1 1, change 2 x, change 3 1, change 4 x⟩
  let some outcome := run control r | throw "refused original control"
  let source := Noctium.SDKScalarElaboration.run TypedWitness.scalarProgram r
  let erased := Noctium.SDKScalarElaboration.run (Noctium.Witness.eraseProgram TypedWitness.scalarProgram) r
  let entry := subject.entry.run context r.env (ledger 17)
  let trace : List ProviderCall := [
    ("read-after-stage", "cache", .key "cache/last"), ("read-cache", "cache", .key "cache/last"),
    ("fetch-value", "lookup", .seed seed), ("read-cache", "cache", .key "cache/last"),
    ("fetch-value", "lookup", .seed seed)]
  unless calls r == trace do throw "different source provider arguments"
  if mask == 0 then
    let writes := [("private", "cache/last", (1 : Fin 256)), ("private", "cache/last", x)]
    let expected := [("cache/last", x)]
    unless source == some (x, writes) && erased == some (x, []) && compact writes == expected &&
        outcome == .completed trace expected x && entry.isOk do
      throw "source stages, erased result or completed journal differed"
  else
    unless source.isNone && erased.isNone do throw "accepted altered reply"
    let .error "helper assertion failed" := entry | throw "wrong entry refusal for altered reply"
    let pending := if mask.testBit 0 then 1 else if mask.testBit 1 then 2 else
      if mask.testBit 3 then 4 else 0
    if pending != 0 then
      let site := if pending == 1 then "read-after-stage" else "read-cache"
      unless outcome == .waiting (trace.take pending) [("cache/last", 1)] site do
        throw "wrong pending read, call prefix or first stage"
    else
      unless outcome == .failed trace && outcome.invocationWrites.isEmpty do
        throw "assertion failure retained writes or stopped calls early"

def main (args : List String) : IO Unit := do
  let [dir] := args | throw (IO.userError "expected SDK artifact directory")
  let planPath := System.FilePath.mk dir / "TypedWitness.ScalarWitness.claim.impact.json"
  let rawPlan ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile planPath))
  unless Noctium.SDKScalarImpact.matchesPlan rawPlan do
    throw (IO.userError "unexpected ScalarWitness plan")
  let file := System.FilePath.mk dir / "TypedWitness.ScalarWitness.claim.witness.control.json"
  let control ← IO.ofExcept (Json.parse (← IO.FS.readFile file))
  unless checked control do throw (IO.userError "unexpected ScalarWitness control")
  let changed ← IO.ofExcept (control.getObj?)
  let wrong : Json := .obj (changed.insert "entry" (toJson "s0d0"))
  if (run wrong ⟨14, 7, 1, 1, 14, 1, 14⟩).isSome then
    throw (IO.userError "accepted changed control entry")
  for (x, seed) in [(0, 255), (1, 1), (14, 7), (255, 0)] do
    for mask in [:32] do IO.ofExcept (exercise control x seed mask)
  IO.println "ScalarWitness checked 7 control theorems, 4 completions, 112 pending reads and 12 failed assertions."
