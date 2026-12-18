import proofs.ConfidentialTokenMintSuccessor

open Lean Noctium Noctium.Verification.NativeRelation
open OpenZeppelinPort ConfidentialTokenMintSuccessor
open ConfidentialTokenMintPairExamples (inputs request ctx intent claim)
open ConfidentialTokenMintInputCompleteness (Inputs)
open ConfidentialTokenMintPair (agrees matchesClaim)

run_cmd do
  let env ← getEnv
  for root in [``source_of_streams, ``inputs_unique, ``committed_successor,
      ``committed_of_streams, ``committed_ledger] do
    unless (env.find? root).any (·.isTheorem) do
      throwError "missing mint successor theorem {root}"
    for ax in ← collectAxioms root do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {root}"

/- Use the existing two-call source fixture. The last twelve public values
stand in for ledger reads. These controls exercise the local input decoder.
The proof separately requires authenticated, matched reads and satisfaction. -/
private def tapes (i : Inputs) : InputStreams :=
  ⟨i.publicValues ++ List.replicate 12 zero, i.seed.map scalar⟩

private def crossed (i : Inputs) : _root_.Bool :=
  agrees intent request i && matchesClaim ctx intent i claim &&
    i.arguments == inputs.arguments && binds i i.arguments (tapes i) &&
    !(binds inputs i.arguments (tapes i)) && !(binds i inputs.arguments (tapes inputs))

-- Both changes preserve the caller claim, including the opening and digest.
example : crossed {inputs with epoch := 7} = Bool.true ∧
    crossed {inputs with seed := inputs.seed.set 0 18} = Bool.true := by decide

def main : IO Unit := do
  let args := inputs.arguments
  let raw := tapes inputs
  unless binds inputs args raw do throw (IO.userError "mint fixture refused")
  let changed := [{inputs with epoch := 7}, {inputs with pk := (6, 7)},
      {inputs with pk := (5, 8)}, {inputs with previous1 := (2, 5)},
      {inputs with previous1 := (1, 6)}, {inputs with previous2 := (4, 4)},
      {inputs with previous2 := (3, 5)}] ++
    (List.range 32).map fun n => {inputs with seed := inputs.seed.set n 18}
  unless changed.all crossed do throw (IO.userError "crossed callee input accepted")
  for malformed in [{raw with privateValues := raw.privateValues.drop 1},
      {raw with privateValues := raw.privateValues ++ [zero]},
      {raw with privateValues := raw.privateValues.set 0 (scalar 256)},
      {raw with publicValues := raw.publicValues.take 6},
      {raw with publicValues := raw.publicValues.set 6 (scalar (2 ^ 64))}] do
    if binds inputs args malformed then throw (IO.userError "invalid mint tape accepted")
  for changedArgs in [args.drop 1, args ++ [zero], args.set 0 one, args.set 1 one,
      args.set 2 (scalar 2)] do
    if binds inputs changedArgs raw then throw (IO.userError "invalid mint arguments accepted")
  IO.println s!"Mint successor checked 5 theorems, {changed.length} same-claim changes and 10 input refusals."
