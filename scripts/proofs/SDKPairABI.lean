import proofs.SDKPairABI

open Lean Noctium.SDKPairABI

private def requestObject (wire : Json) := Json.mkObj [("request", wire)]

/-- Keep the private argument, callback argument and answer independent.
The crossed callback still carries a well-formed pair. -/
def main (args : List String) : IO Unit := do
  if let [path] := args then
    let cases ← IO.ofExcept (Json.parse (← IO.FS.readFile path) >>= Json.getArr?)
    unless cases.size ≥ 22 do throw (IO.userError "missing malformed wire cases")
    for wire in cases do
      unless (decodePair wire).isNone do throw (IO.userError "accepted malformed wire")
    IO.println s!"Lean rejected all {cases.size} malformed TypeScript pair inputs."
    return
  unless args.isEmpty do throw (IO.userError "expected at most one malformed input file")
  let route : Route := ⟨"pair", "noctium.pair.v1", "pair"⟩
  let pub := Json.mkObj [("expected", toJson "7")]
  let answer := encodePair ⟨7, true⟩
  for n in [:256] do
    for flag in [false, true] do
      let amount := Fin.ofNat 256 n
      let wire := encodePair ⟨amount, flag⟩
      let input := requestObject wire
      let other := requestObject (encodePair ⟨amount, !flag⟩)
      let some r := decode pub input route input answer
        | throw (IO.userError "rejected canonical pair")
      unless r.expected.val == 7 && r.request.amount.val == n && r.request.okay == flag &&
          r.answer.amount.val == 7 && r.answer.okay do
        throw (IO.userError "crossed pair fields")
      unless (decode pub input route other answer).isNone do
        throw (IO.userError "accepted crossed callback argument")
      for bad in [{route with name := "other"}, {route with operation := "noctium.pair.v2"},
          {route with capability := "lookup"}] do
        unless (decode pub input bad input answer).isNone do
          throw (IO.userError "accepted wrong provider route")
      IO.println (Json.mkObj [("amount", toJson n), ("okay", toJson flag), ("wire", wire)]).compress
