import Noctium.Compiler

open scoped Noctium
open Noctium

noctium_circuit raiseInputs where
  public limit : UInt 64
end

noctium_contract CounterRaise where
  counter total
  entry update uses raiseInputs where
    raise total to limit
  end
end

#guard (CounterRaise.validate Capabilities.source).isOk

run_cmd do
  let [ep] := CounterRaise.entrypoints | throwError "expected update"
  let ctx : EvalContext := {modulus := Field.modulus, poseidon2 := fun _ _ _ => .error "unused"}
  for prior in [0, 7, 11, 2 ^ 64 - 1] do
    let .ok (_, after) := ep.run ctx [("limit", .uint (2 ^ 64 - 1) 7)]
      {trees := [("total", .scalar (.uint (2 ^ 64 - 1) prior))]}
      | throwError "counter bound failed"
    unless after.trees.lookup "total" == some (.scalar (.uint (2 ^ 64 - 1) (max prior 7))) do
      throwError "wrong counter bound"
  let hidden := {ep with circuit := {ep.circuit with inputs := ep.circuit.inputs.map fun input => {input with visibility := .private}}}
  let .error diagnostic := Disclosure.entrypoint hidden | throwError "accepted a private limit"
  unless diagnostic.message.contains "undisclosed private parameter 'limit'" do
    throwError "wrong disclosure refusal"
