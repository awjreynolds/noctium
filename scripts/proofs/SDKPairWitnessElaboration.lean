import proofs.SDKPairWitnessElaboration

open Lean Noctium Noctium.SDKPairWitnessVerification Noctium.SDKPairWitnessElaboration

run_cmd do
  let env ← getEnv
  for root in [``recover, ``env_injective, ``run_iff, ``admission_of_success] do
    unless (env.find? root).any (·.isTheorem) do
      throwError "missing PairWitness elaboration theorem {root}"
    for ax in ← Lean.collectAxioms root do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unapproved axiom {ax} in {root}"

/-- The reply need not echo the request. Any typed request works. -/
example (ctx : EvalContext) (modulus : ctx.modulus = Field.modulus)
    (expected old : Fin 256) (request : Pair) :
    subject.entry.run ctx (frame (.uint 255 expected.val) (.native request.amount.val)
      (.native request.okay.toNat) (.native expected.val) (.native 1)) (ledger old) =
      .ok (result expected, ledger expected) := by
  let r : Request := ⟨expected, request, ⟨expected, Bool.true⟩⟩
  apply (run_iff ctx modulus _ _ _ _ _ _ _ _).mpr
  exact ⟨r, rfl, ⟨rfl, rfl⟩, rfl, rfl, fun other same => env_injective other r same.symm⟩

private def check : Except String Unit := do
  let context : EvalContext := {modulus := Field.modulus, poseidon2 := fun _ _ _ => .error "unused"}
  let run := fun env => subject.entry.run context env (ledger 17)
  let x : Value := .uint 255 255
  let lo : Value := .native 0
  let hi : Value := .native 255
  let yes : Value := .native 1
  let good := frame x lo lo hi yes
  let (out, after) ← run good
  unless out == result 255 && after.cells == (ledger 255).cells do
    throw "wrong PairWitness result or total"
  -- Change each tag without changing the underlying scalar. The last two
  -- controls have a valid reply but an out-of-range private request.
  for (bad, reason) in [
      (frame (.uint 256 255) lo lo hi yes, "input type mismatch for 'expected'"),
      (frame x (.uint 255 0) lo hi yes, "input type mismatch for 'request.amount'"),
      (frame x lo (.bool Bool.false) hi yes, "input type mismatch for 'request.okay'"),
      (frame x lo lo x yes, "input type mismatch for '$helper7'"),
      (frame x lo lo hi (.bool Bool.true), "input type mismatch for '$helper8'"),
      (frame x (.native 256) lo hi yes, "scalar conversion exceeds unsigned bound"),
      (frame x lo (.native 2) hi yes, "scalar conversion exceeds unsigned bound")] do
    match run bad with
    | .ok _ => throw "accepted malformed PairWitness frame"
    | .error message => unless message == reason do throw message

def main (args : List String) : IO Unit := do
  unless args.isEmpty do throw (IO.userError "expected no arguments")
  IO.ofExcept check
  IO.println "PairWitness recovered unique typed inputs from five declared slots. Rejected five mistyped and two out-of-range inputs."
