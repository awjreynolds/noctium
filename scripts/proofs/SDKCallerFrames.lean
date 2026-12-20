import proofs.SDKPairCallerConformance

open Lean Noctium.SDKPairComposition Noctium.SDKPairCallerConformance

private def encodePrivate (f : Forward) : Json :=
  Json.mkObj [
    ("opening", toJson (toString f.opening.val)),
    ("requestAmount", toJson (toString f.request.amount.val)),
    ("requestOkay", toJson f.request.okay),
    ("expected", toJson (toString f.expected.val))]

private def encodeState (route : List Nat) : Json :=
  Json.mkObj [("route", Json.mkObj [("kind", toJson "bytes"), ("values", toJson route)])]

/-- Emit the caller's private request and expected return alongside the
read-only route state. The opening and route stay fixed throughout the sweep. -/
def main : IO Unit := do
  let opening : Opening := ⟨101, by decide⟩
  let route := List.range 32
  let publicInput := Json.mkObj []
  let state := encodeState route
  for amount in [:256] do
    for okay in [false, true] do
      for expected in [:256] do
        let f : Forward := ⟨opening, ⟨Fin.ofNat 256 amount, okay⟩, Fin.ofNat 256 expected⟩
        let privateInput := encodePrivate f
        let some (decodedRoute, decoded) := decode (project publicInput privateInput state)
          | throw <| IO.userError "caller ABI rejected an encoded frame"
        unless decodedRoute == route && decoded.fields == f.fields do
          throw <| IO.userError "caller ABI changed an encoded frame"
        IO.println (Json.mkObj [
          ("public", publicInput), ("private", privateInput), ("state", state)]).compress
