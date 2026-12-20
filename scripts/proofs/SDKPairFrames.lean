import proofs.SDKPairABI

open Lean Noctium.SDKPairABI

/-- Both claim entrypoints use the same pair ABI. Emit every accepted
public expectation and private request with a separately encoded reply. -/
def main : IO Unit := do
  for expected in [:256] do
    let expectedByte := Fin.ofNat 256 expected
    let publicInput := encodePublic expectedByte
    let reply := encodePair ⟨expectedByte, true⟩
    for amount in [:256] do
      for okay in [false, true] do
        let privateInput := encodeRequest ⟨Fin.ofNat 256 amount, okay⟩
        let providerArgs := privateInput
        let some request := decode publicInput privateInput pairRoute providerArgs reply
          | throw <| IO.userError "pair ABI rejected an encoded frame"
        unless request.expected.val == expected && request.request.amount.val == amount &&
            request.request.okay == okay && request.answer.amount.val == expected &&
            request.answer.okay do
          throw <| IO.userError "pair ABI changed an encoded frame"
        let provider := Json.mkObj [
          ("name", toJson pairRoute.name),
          ("operation", toJson pairRoute.operation),
          ("capability", toJson pairRoute.capability),
          ("args", providerArgs),
          ("reply", reply)]
        IO.println (Json.mkObj [
          ("public", publicInput), ("private", privateInput), ("provider", provider)]).compress
