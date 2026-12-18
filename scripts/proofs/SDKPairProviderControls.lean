import proofs.SDKPairProvider

open Noctium SDKPairProvider

def main : IO Unit := do
  let p := TypedWitness.pairProgram
  let [helper, claim] := p.declarations | throw (IO.userError "expected two declarations")
  let [binding, amount, flag, writeStep, disclosure] := claim.body
    | throw (IO.userError "unexpected claim")
  let crossed := {helper with body :=
    [.return (some (.witnessCall "fetch-pair" "pair" [.ref "expected"]))]}
  let bodies := [
    [binding, flag, amount, writeStep, disclosure], [binding, amount, writeStep, flag, disclosure],
    [binding, amount, writeStep, disclosure], [binding, flag, writeStep, disclosure]]
  for body in bodies do
    unless (extract {p with declarations := [helper, {claim with body}]}).isNone do
      throw (IO.userError "accepted altered guard")
  unless (extract {p with declarations := [crossed, claim]}).isNone do
    throw (IO.userError "accepted crossed callback")
  IO.println "Rejected crossed callback and four altered guard schedules"
