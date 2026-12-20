import proofs.SDKInspectABI

open Lean Noctium.SDKInspectABI

def main : IO Unit := do
  let privateWire := encodePrivate
  unless decodePrivate privateWire == some () do
    throw (IO.userError "inspect private input roundtrip disagrees")
  let stdout ← IO.getStdout
  for h : n in [:65536] do
    let amount : Fin 65536 := ⟨n, h.upper⟩
    let resultWire := encodeResult amount
    unless decodeResult resultWire == some amount do
      throw (IO.userError s!"inspect result roundtrip disagrees at {n}")
    for allow in [false, true] do
      let publicWire := encodePublic allow
      unless decodePublic publicWire == some allow do
        throw (IO.userError s!"inspect public input roundtrip disagrees for allowCall={allow}")
      for spent in [false, true] do
        let stateWire := encodeState amount spent
        unless decodeState stateWire == some (amount, spent) do
          throw (IO.userError s!"inspect state roundtrip disagrees at {n} for spent={spent}")
        stdout.putStrLn (Json.arr #[publicWire, privateWire, stateWire, resultWire]).compress
