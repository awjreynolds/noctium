import proofs.SDKScalarABI

open Lean Noctium.SDKScalarABI Noctium.SDKScalarVerification

/-- Serialize the scalar ABI projection in invocation order. The route metadata
is checked by the decoder. Only reply payloads cross this test boundary. -/
def main : IO Unit := do
  for x in [:256] do
    for seed in [:256] do
      let expected : Fin 256 := Fin.ofNat 256 x
      let secret : Fin 256 := Fin.ofNat 256 seed
      let request := Request.mk expected secret 1 1 expected 1 expected
      let frame := encode request
      unless (decode frame).map encode == some frame do
        throw <| IO.userError "scalar ABI round trip failed"
      let publicFields := Json.mkObj (frame.publicFields.map fun (k,v) => (k, .str v))
      let privateFields := Json.mkObj (frame.privateFields.map fun (k,v) => (k, .str v))
      let replies := toJson (frame.replies.map Prod.snd)
      IO.println ("{\"public\":" ++ publicFields.compress ++ ",\"private\":" ++
        privateFields.compress ++ ",\"replies\":" ++ replies.compress ++ "}")
